/* Yamaha YZF-R6 3D driving view - Phase 10
 * Three.js is loaded from a pinned CDN build. If WebGL or the CDN is unavailable,
 * the original Canvas 2D POV remains active as a fallback.
 */
import * as THREE from 'https://cdn.jsdelivr.net/npm/three@0.187.0/build/three.module.js';

(() => {
  'use strict';
  const canvas = document.getElementById('pov3dCanvas');
  const host = canvas && canvas.parentElement;
  if (!canvas || !host) return;

  let renderer, scene, camera, cockpit, cockpitFallback, roadGroup;
  const wheelRotors = [];
  let last = 0;
  let raf = 0;
  let disposed = false;
  let resizeObserver = null;
  const moving = [];
  const trafficVehicles = [];
  const trafficState = { enabled: true, hits: 0, lastHitAt: -Infinity };
  let centerMarkInstances = null;
  const centerMarkPaths = [];
  let steering = 0;
  let leanAngle = 0;
  let chassisPitch = 0;
  const clock = new THREE.Clock();
  const mobile = matchMedia('(pointer:coarse)').matches || innerWidth < 900;
  const loopLength = 520;
  let fullBike = null;
  let bikeWheels = [];
  let viewMode = 'pov';
  let uiTick = 0;
  const lapRun = { state: 'idle', startDistance: 0, startTime: 0, elapsed: 0, best: null };
  const raceRun = { state: 'idle', startDistance: 0, startTime: 0, elapsed: 0, laps: 3, restoreTraffic: null, finishPosition: null, contactCount: 0, lastContactAt: -Infinity, lastContactOpponent: null };
  const RACE_CONTACT = { longitudinal: 1.55, lateral: 0.82, globalCooldownMs: 1100, opponentCooldown: 2.4 };
  const raceOpponents = [];
  const RACE_LAPS = 3;
  const LAP_KEY = 'ecuLab.r6.bestLap.v1';
  const v3 = (x, y, z) => new THREE.Vector3(x, y, z);
  const roadXAt = (z) => 3.15 * Math.sin((Math.PI * 2 * z) / loopLength) + 0.72 * (Math.sin((Math.PI * 4 * z) / loopLength + 0.35) - Math.sin(0.35));
  const roadSlopeAt = (z) => (3.15 * Math.PI * 2 / loopLength) * Math.cos((Math.PI * 2 * z) / loopLength) + (0.72 * Math.PI * 4 / loopLength) * Math.cos((Math.PI * 4 * z) / loopLength + 0.35);
  const roadYawAt = (z) => Math.atan(roadSlopeAt(z));
  const roadPoint = (z, offset = 0) => ({ x: roadXAt(z) + Math.cos(roadYawAt(z)) * offset, z: z - Math.sin(roadYawAt(z)) * offset });
  const wrapLoopDelta = (delta) => {
    let value = delta % loopLength;
    if (value > loopLength / 2) value -= loopLength;
    if (value < -loopLength / 2) value += loopLength;
    return value;
  };

  const mat = (color, roughness = 0.78, metalness = 0.04, extra = {}) =>
    new THREE.MeshStandardMaterial({ color, roughness, metalness, ...extra });

  const M = {
    asphalt: mat(0x343b40, 0.96),
    shoulder: mat(0x62645e, 0.98),
    grass: mat(0x58664e, 1),
    white: mat(0xe6e5dc, 0.8),
    yellow: mat(0xd2b45b, 0.8),
    concrete: mat(0xaaa99f, 0.95),
    wall: mat(0xd2cec2, 0.96),
    roof: mat(0x41484c, 0.95),
    darkRoof: mat(0x343a3e, 0.94),
    glass: mat(0x263f4b, 0.28, 0.2, { transparent: true, opacity: 0.74 }),
    foliageA: mat(0x446b4c, 1),
    foliageB: mat(0x587a50, 1),
    trunk: mat(0x665542, 1),
    pole: mat(0x565d60, 0.8, 0.35),
    metal: mat(0x9aa6ad, 0.38, 0.76),
    black: mat(0x10151a, 0.68, 0.12),
    rubber: mat(0x171a1c, 0.96),
    blue: mat(0x17659a, 0.36, 0.32),
    blueDark: mat(0x0d2e48, 0.42, 0.28),
    red: mat(0xbd2635, 0.42, 0.18),
    screen: mat(0x14232b, 0.26, 0.18, { emissive: 0x07131b, emissiveIntensity: 0.24 }),
    lamp: mat(0xd9e9f2, 0.25, 0.05, { emissive: 0x9dbac8, emissiveIntensity: 0.35 })
  };

  function addMesh(parent, geometry, material, position, scale, rotation) {
    const mesh = new THREE.Mesh(geometry, material);
    if (position) mesh.position.set(position[0], position[1], position[2]);
    if (scale) mesh.scale.set(scale[0], scale[1], scale[2]);
    if (rotation) mesh.rotation.set(rotation[0], rotation[1], rotation[2]);
    mesh.frustumCulled = true;
    parent.add(mesh);
    return mesh;
  }

  function addRod(parent, start, end, radius, material, radial = 8) {
    const a = v3(...start), b = v3(...end), dir = b.clone().sub(a);
    const mesh = new THREE.Mesh(new THREE.CylinderGeometry(radius, radius, dir.length(), radial), material);
    mesh.position.copy(a.add(b).multiplyScalar(0.5));
    mesh.quaternion.setFromUnitVectors(v3(0, 1, 0), dir.normalize());
    parent.add(mesh);
    return mesh;
  }

  function makeRoadRibbon(inner, outer, y, steps = 150) {
    const positions = [], indices = [];
    for (let i = 0; i <= steps; i++) {
      const z = 20 - loopLength * i / steps;
      const a = roadPoint(z, inner), b = roadPoint(z, outer);
      positions.push(a.x, y, a.z, b.x, y, b.z);
      if (i < steps) {
        const n = i * 2;
        indices.push(n, n + 1, n + 2, n + 1, n + 3, n + 2);
      }
    }
    const geo = new THREE.BufferGeometry();
    geo.setAttribute('position', new THREE.Float32BufferAttribute(positions, 3));
    geo.setIndex(indices);
    geo.computeVertexNormals();
    return geo;
  }

  function placeOnRoad(object, z, offset) {
    const p = roadPoint(z, offset);
    object.position.x = p.x;
    object.position.z = p.z;
    object.rotation.y = roadYawAt(z);
    object.userData.roadOffset = offset;
    object.userData.pathZ = z;
  }

  function createTrafficCar(index) {
    const root = new THREE.Group();
    root.name = `AI traffic car ${index + 1}`;
    const paint = [0x2b6f9d, 0xc6cbd0, 0x9b3036, 0x252b31, 0xd5bd74][index % 5];
    const bodyMat = mat(paint, 0.42, 0.26);
    const glassMat = mat(0x20343d, 0.22, 0.18, { transparent: true, opacity: 0.82 });
    const tireMat = M.rubber;
    const wheels = [];
    addMesh(root, new THREE.BoxGeometry(1.72, 0.52, 3.18), bodyMat, [0, 0.67, 0.02]);
    addMesh(root, new THREE.BoxGeometry(1.43, 0.62, 1.58), glassMat, [0, 1.18, -0.12]);
    addMesh(root, new THREE.BoxGeometry(1.58, 0.12, 0.62), bodyMat, [0, 1.48, 0.73]);
    addMesh(root, new THREE.BoxGeometry(1.58, 0.1, 0.5), bodyMat, [0, 0.98, -1.25]);
    for (const side of [-1, 1]) {
      for (const z of [-1.02, 1.04]) {
        const wheel = new THREE.Mesh(new THREE.CylinderGeometry(0.34, 0.34, 0.2, 12), tireMat);
        wheel.rotation.z = Math.PI / 2;
        wheel.position.set(side * 0.83, 0.39, z);
        root.add(wheel); wheels.push(wheel);
      }
      addMesh(root, new THREE.BoxGeometry(0.08, 0.15, 0.24), M.lamp,
        [side * 0.62, 0.74, -1.59]);
      addMesh(root, new THREE.BoxGeometry(0.1, 0.13, 0.2), M.red,
        [side * 0.62, 0.74, 1.62]);
    }
    addMesh(root, new THREE.BoxGeometry(0.38, 0.035, 0.08), M.black, [0, 0.61, -1.64]);
    root.userData.wheels = wheels;
    return root;
  }

  function createTrafficBike(index) {
    const root = new THREE.Group();
    root.name = `AI traffic motorcycle ${index + 1}`;
    const paint = mat(index % 2 ? 0xd33b35 : 0xe2e4e6, 0.38, 0.22);
    const wheelSet = [];
    for (const z of [-0.92, 0.92]) {
      const wheel = new THREE.Mesh(new THREE.CylinderGeometry(0.32, 0.32, 0.14, 14), M.rubber);
      wheel.rotation.z = Math.PI / 2;
      wheel.position.set(0, 0.34, z);
      root.add(wheel); wheelSet.push(wheel);
    }
    addRod(root, [-0.12, 0.38, 0.72], [-0.12, 0.68, -0.48], 0.045, M.metal, 7);
    addRod(root, [0.12, 0.38, 0.72], [0.12, 0.68, -0.48], 0.045, M.metal, 7);
    addMesh(root, new THREE.BoxGeometry(0.38, 0.37, 0.52), M.black, [0, 0.62, 0.12]);
    addMesh(root, new THREE.SphereGeometry(1, 14, 10), paint, [0, 0.94, -0.1], [0.26, 0.19, 0.4]);
    addMesh(root, new THREE.BoxGeometry(0.28, 0.16, 0.42), M.black, [0, 0.77, 0.57]);
    addMesh(root, new THREE.SphereGeometry(0.08, 10, 8), M.lamp, [0, 0.83, -0.56]);
    addRod(root, [-0.39, 1.0, -0.29], [0.39, 1.0, -0.29], 0.025, M.metal, 7);
    root.userData.wheels = wheelSet;
    return root;
  }

  function createTraffic() {
    // Three cars and three motorcycles are intentionally low-poly for mobile GPU budgets.
    const seeds = [
      { z: -34, lane: -2.45, speed: 13.5, bike: false },
      { z: -102, lane: 2.45, speed: 16.2, bike: true },
      { z: -178, lane: -2.45, speed: 11.8, bike: false },
      { z: 72, lane: 2.45, speed: 14.4, bike: false },
      { z: 148, lane: -2.45, speed: 17.1, bike: true },
      { z: 232, lane: 2.45, speed: 12.6, bike: true }
    ];
    seeds.forEach((seed, index) => {
      const object = seed.bike ? createTrafficBike(index) : createTrafficCar(index);
      scene.add(object);
      placeOnRoad(object, seed.z, seed.lane);
      trafficVehicles.push({ ...seed, pathZ: seed.z, targetLane: seed.lane, object, cooldown: 0, laneCooldown: 1.5 + index * 0.7, index });
    });
    window.__R6_TRAFFIC_INFO__ = { enabled: true, vehicles: trafficVehicles.length, collisions: 0, ai: 'lane-keeping + safe overtaking' };
  }

  function createRaceOpponents() {
    // Three lightweight motorcycle rivals are separate from ambient traffic.
    // Their progress is measured in metres on the same 520 m circuit as the player.
    const seeds = [
      { name: 'Rival A', lane: -2.55, startOffset: 5, baseSpeed: 28.4, paint: 0 },
      { name: 'Rival B', lane: 2.55, startOffset: -8, baseSpeed: 30.2, paint: 1 },
      { name: 'Rival C', lane: 0, startOffset: -18, baseSpeed: 31.5, paint: 2 }
    ];
    seeds.forEach((seed, index) => {
      const object = createTrafficBike(index + 1);
      object.name = `Race ${seed.name}`;
      object.visible = false;
      scene.add(object);
      raceOpponents.push({ ...seed, object, progress: seed.startOffset, speed: seed.baseSpeed * 0.72,
        targetLane: seed.lane, homeLane: seed.lane, laneCooldown: 0.8 + index * 0.35,
        drivingState: 'cruise', passes: 0, yields: 0, hitCooldown: 0, contactTimer: 0, contactCount: 0 });
    });
    window.__R6_RACE_INFO__ = { state: 'idle', laps: RACE_LAPS, opponents: raceOpponents.length, position: null, contacts: 0, lastContactOpponent: null };
  }

  function setAmbientTrafficEnabled(enabled) {
    trafficState.enabled = !!enabled;
    trafficVehicles.forEach((item) => { item.object.visible = trafficState.enabled; });
    const button = document.getElementById('r6TrafficToggle');
    if (button) {
      button.textContent = trafficState.enabled ? 'รถ AI: เปิด' : 'รถ AI: ปิด';
      button.setAttribute('aria-pressed', String(trafficState.enabled));
    }
    if (window.__R6_TRAFFIC_INFO__) window.__R6_TRAFFIC_INFO__.enabled = trafficState.enabled;
  }

  function restoreAmbientTraffic() {
    if (raceRun.restoreTraffic !== null) setAmbientTrafficEnabled(raceRun.restoreTraffic);
    raceRun.restoreTraffic = null;
  }

  function createRoad() {
    roadGroup = new THREE.Group();
    scene.add(roadGroup);

    // Continuous looping S-curve road. The path is periodic, so the scenery can recycle without a visible seam.
    addMesh(roadGroup, new THREE.PlaneGeometry(150, loopLength + 30), M.grass,
      [0, -0.09, -loopLength / 2], [1, 1, 1], [-Math.PI / 2, 0, 0]);
    const asphalt = new THREE.Mesh(makeRoadRibbon(-5.65, 5.65, -0.035), M.asphalt);
    asphalt.frustumCulled = false;
    roadGroup.add(asphalt);
    for (const side of [-1, 1]) {
      const shoulder = new THREE.Mesh(makeRoadRibbon(side > 0 ? 5.65 : -7.6, side > 0 ? 7.6 : -5.65, -0.027), M.shoulder);
      shoulder.frustumCulled = false;
      roadGroup.add(shoulder);
      const edge = new THREE.Mesh(makeRoadRibbon(side > 0 ? 5.36 : -5.48, side > 0 ? 5.48 : -5.36, -0.008), M.white);
      edge.frustumCulled = false;
      roadGroup.add(edge);
    }
    const centerGeometry = new THREE.BoxGeometry(0.14, 0.014, 5.2);
    centerMarkInstances = new THREE.InstancedMesh(centerGeometry, M.yellow, 40);
    centerMarkInstances.instanceMatrix.setUsage(THREE.DynamicDrawUsage);
    roadGroup.add(centerMarkInstances);
    const markMatrix = new THREE.Matrix4();
    const markPosition = new THREE.Vector3();
    const markQuaternion = new THREE.Quaternion();
    const markScale = new THREE.Vector3(1, 1, 1);
    for (let i = 0; i < 40; i++) {
      const z = 13 - i * 13;
      centerMarkPaths.push(z);
      const p = roadPoint(z, 0);
      markPosition.set(p.x, -0.008, p.z);
      markQuaternion.setFromEuler(new THREE.Euler(0, roadYawAt(z), 0));
      markMatrix.compose(markPosition, markQuaternion, markScale);
      centerMarkInstances.setMatrixAt(i, markMatrix);
    }
    centerMarkInstances.instanceMatrix.needsUpdate = true;

    // Moving start/finish strip, recycled once per 520 m circuit.
    const gate = new THREE.Group();
    for (let i = 0; i < 24; i++) {
      const offset = -5.4 + i * 0.47;
      addMesh(gate, new THREE.BoxGeometry(0.48, 0.018, 1.55), M.white,
        [offset, -0.005, 0], [1, 1, 1], [0, 0, 0]);
    }
    placeOnRoad(gate, -loopLength + 20, 0);
    moving.push(gate);
    gate.userData.isFinishGate = true;

    // Japanese roadside homes, trees and utility poles follow the same road centreline.
    for (let i = 0; i < 9; i++) {
      const z = -17 - i * 56;
      for (const side of [-1, 1]) {
        const house = createHouse(i, side);
        placeOnRoad(house, z - (side > 0 ? 0 : 8), side * (11.5 + (i % 3) * 2.2));
        scene.add(house);
        moving.push(house);
      }
    }
    for (let i = 0; i < 16; i++) {
      const side = i % 2 ? 1 : -1;
      const z = -12 - i * 32;
      const tree = createTree(i);
      placeOnRoad(tree, z, side * (8.8 + (i % 3) * 1.1));
      scene.add(tree);
      moving.push(tree);
    }
    for (let i = 0; i < 10; i++) {
      const side = i % 2 ? 1 : -1;
      const z = -23 - i * 50;
      const pole = createUtilityPole();
      placeOnRoad(pole, z, side * (8.2 + (i % 2) * 0.4));
      scene.add(pole);
      moving.push(pole);
    }
    for (const side of [-1, 1]) {
      const machine = createVendingMachine();
      placeOnRoad(machine, -90 - (side > 0 ? 0 : 34), side * 8.1);
      scene.add(machine);
      moving.push(machine);
    }
  }

  function createHouse(index, side) {
    const g = new THREE.Group();
    const width = 4.2 + (index % 3) * 0.65;
    const height = 2.7 + (index % 2) * 0.25;
    const depth = 4.1 + (index % 2) * 0.5;
    addMesh(g, new THREE.BoxGeometry(width, height, depth), index % 2 ? M.wall : M.concrete,
      [0, height / 2 + 0.05, 0]);
    const roofMat = index % 2 ? M.darkRoof : M.roof;
    addMesh(g, new THREE.ConeGeometry(width * 0.78, 1.05, 4), roofMat,
      [0, height + 0.55, 0], [1, 1, depth / width], [0, Math.PI / 4, 0]);
    const windowMat = mat(index % 2 ? 0x425c67 : 0x344c57, 0.34, 0.12);
    for (const x of [-width * 0.27, width * 0.27]) {
      addMesh(g, new THREE.BoxGeometry(0.72, 0.82, 0.035), windowMat,
        [x, 1.55, side > 0 ? -depth / 2 - 0.025 : depth / 2 + 0.025],
        [1, 1, 1], [0, side > 0 ? 0 : Math.PI, 0]);
    }
    addMesh(g, new THREE.BoxGeometry(0.72, 1.6, 0.06), mat(0x665448, 0.92),
      [width * 0.06, 0.82, side > 0 ? -depth / 2 - 0.04 : depth / 2 + 0.04],
      [1, 1, 1], [0, side > 0 ? 0 : Math.PI, 0]);
    return g;
  }

  function createTree(index) {
    const g = new THREE.Group();
    const h = 2.2 + (index % 4) * 0.35;
    addMesh(g, new THREE.CylinderGeometry(0.11, 0.17, h, 7), M.trunk, [0, h / 2, 0]);
    const foliage = index % 2 ? M.foliageA : M.foliageB;
    addMesh(g, new THREE.IcosahedronGeometry(1.05 + (index % 3) * 0.08, 1), foliage,
      [0, h + 0.25, 0], [1, 1.22, 0.92]);
    addMesh(g, new THREE.IcosahedronGeometry(0.67, 1), M.foliageB,
      [0.42, h + 0.55, 0.08], [1, 0.95, 0.9]);
    return g;
  }

  function createUtilityPole() {
    const g = new THREE.Group();
    addMesh(g, new THREE.CylinderGeometry(0.055, 0.09, 7.8, 7), M.pole, [0, 3.9, 0]);
    addMesh(g, new THREE.BoxGeometry(2.15, 0.11, 0.11), M.pole, [0.45, 7.35, 0]);
    for (const x of [-0.35, 0.45, 1.25]) {
      addMesh(g, new THREE.CylinderGeometry(0.045, 0.045, 0.18, 7), M.black,
        [x, 7.2, 0]);
    }
    return g;
  }

  function createVendingMachine() {
    const g = new THREE.Group();
    addMesh(g, new THREE.BoxGeometry(0.82, 1.82, 0.5), mat(0xd7d9d3, 0.62, 0.04), [0, 0.91, 0]);
    addMesh(g, new THREE.BoxGeometry(0.68, 0.98, 0.025), mat(0x183e55, 0.38, 0.1), [0, 1.18, -0.265]);
    const cans = [0xd95b43, 0xe8c96c, 0x7eb4c7, 0x4b8c67, 0xe5e7e0, 0xb94a50];
    for (let i = 0; i < 6; i++) {
      addMesh(g, new THREE.CylinderGeometry(0.055, 0.055, 0.16, 8), mat(cans[i], 0.45, 0.02),
        [-0.22 + (i % 3) * 0.22, 1.42 - Math.floor(i / 3) * 0.28, -0.29],
        [1, 1, 1], [Math.PI / 2, 0, 0]);
    }
    addMesh(g, new THREE.BoxGeometry(0.18, 0.27, 0.035), M.black, [0.22, 0.43, -0.275]);
    return g;
  }

  function createCockpit() {
    cockpit = new THREE.Group();
    scene.add(cockpit);

    // Tank and front nose are purpose-built low-poly placeholders until the complete R6 body mesh is supplied.
    addMesh(cockpit, new THREE.SphereGeometry(1, 24, 16), M.blue,
      [0, 0.58, 2.08], [0.52, 0.28, 0.72]);
    addMesh(cockpit, new THREE.SphereGeometry(1, 20, 14), M.blueDark,
      [0, 0.56, 0.68], [0.7, 0.25, 0.48]);
    addMesh(cockpit, new THREE.SphereGeometry(1, 20, 14), M.black,
      [0, 0.44, 0.91], [0.56, 0.11, 0.42]);
    addMesh(cockpit, new THREE.SphereGeometry(1, 18, 12), M.red,
      [0, 0.39, 0.49], [0.16, 0.045, 0.08]);

    // Tank filler cap and engraved rim.
    addMesh(cockpit, new THREE.CylinderGeometry(0.135, 0.145, 0.025, 24), M.metal,
      [0, 0.852, 2.12]);
    addMesh(cockpit, new THREE.CylinderGeometry(0.095, 0.1, 0.028, 20), M.black,
      [0, 0.869, 2.12]);
    for (let i = 0; i < 6; i++) {
      const a = i * Math.PI / 3;
      addMesh(cockpit, new THREE.SphereGeometry(0.012, 6, 5), M.white,
        [Math.cos(a) * 0.112, 0.873, 2.12 + Math.sin(a) * 0.112]);
    }

    // Windshield and upper cowl.
    addMesh(cockpit, new THREE.SphereGeometry(1, 20, 14), M.glass,
      [0, 0.92, 0.22], [0.31, 0.3, 0.075]);
    addMesh(cockpit, new THREE.BoxGeometry(0.72, 0.035, 0.06), M.black,
      [0, 0.79, 0.36]);

    // Triple clamp and clip-on bars.
    addMesh(cockpit, new THREE.CylinderGeometry(0.34, 0.36, 0.065, 24), M.metal,
      [0, 0.86, 0.91]);
    addMesh(cockpit, new THREE.CylinderGeometry(0.26, 0.26, 0.07, 24), M.black,
      [0, 0.905, 0.91]);
    addRod(cockpit, [-0.78, 0.98, 0.83], [0.78, 0.98, 0.83], 0.025, M.metal, 10);
    for (const side of [-1, 1]) {
      addRod(cockpit, [side * 0.38, 0.97, 0.83], [side * 0.73, 0.93, 0.93], 0.032, M.black, 10);
      addRod(cockpit, [side * 0.69, 0.93, 0.93], [side * 0.88, 0.93, 1.06], 0.042, M.rubber, 12);
      addRod(cockpit, [side * 0.39, 0.88, 0.85], [side * 0.44, 0.77, 0.7], 0.018, M.metal, 8);
      addRod(cockpit, [side * 0.43, 0.77, 0.7], [side * 0.78, 0.78, 0.78], 0.012, M.metal, 7);

      // Lever pivots and switch housings.
      addMesh(cockpit, new THREE.BoxGeometry(0.19, 0.13, 0.16), M.black,
        [side * 0.53, 1.02, 0.78]);
      addMesh(cockpit, new THREE.BoxGeometry(0.085, 0.045, 0.06), M.red,
        [side * 0.51, 1.105, 0.78]);
      addRod(cockpit, [side * 0.66, 0.98, 0.86], [side * 0.9, 0.91, 0.73], 0.012, M.metal, 7);
      addRod(cockpit, [side * 0.9, 0.91, 0.73], [side * 0.98, 0.9, 0.56], 0.009, M.metal, 7);

      // Mirror stalks and mirror shells.
      addRod(cockpit, [side * 0.57, 1.02, 0.58], [side * 0.91, 1.2, 0.3], 0.018, M.metal, 8);
      addRod(cockpit, [side * 0.91, 1.2, 0.3], [side * 1.04, 1.32, 0.16], 0.016, M.black, 8);
      addMesh(cockpit, new THREE.BoxGeometry(0.34, 0.12, 0.075), M.black,
        [side * 1.04, 1.34, 0.12], [1, 1, 1], [0, side * -0.12, side * -0.08]);
      addMesh(cockpit, new THREE.BoxGeometry(0.27, 0.073, 0.012), M.glass,
        [side * 1.04, 1.345, 0.075], [1, 1, 1], [0, side * -0.12, side * -0.08]);
    }

    // Front fork tops and small fasteners visible around the cowl.
    for (const side of [-1, 1]) {
      addMesh(cockpit, new THREE.CylinderGeometry(0.052, 0.052, 0.19, 12), M.metal,
        [side * 0.39, 0.68, 0.56]);
      addMesh(cockpit, new THREE.CylinderGeometry(0.032, 0.032, 0.04, 12), M.black,
        [side * 0.39, 0.79, 0.56]);
      addMesh(cockpit, new THREE.SphereGeometry(0.025, 8, 6), M.metal,
        [side * 0.57, 0.61, 0.73]);
    }
  }

  function createBikeWheel(parent, z) {
    const pivot = new THREE.Group();
    pivot.position.set(0, 0.37, z);
    const tire = new THREE.Mesh(new THREE.CylinderGeometry(0.355, 0.355, 0.19, 28), M.rubber);
    tire.rotation.z = Math.PI / 2;
    pivot.add(tire);
    const rim = new THREE.Mesh(new THREE.CylinderGeometry(0.245, 0.245, 0.205, 24), M.metal);
    rim.rotation.z = Math.PI / 2;
    pivot.add(rim);
    for (const side of [-1, 1]) {
      const disc = new THREE.Mesh(new THREE.CylinderGeometry(0.205, 0.205, 0.012, 24), mat(0x89949a, 0.4, 0.82));
      disc.rotation.z = Math.PI / 2;
      disc.position.x = side * 0.105;
      pivot.add(disc);
      const hub = new THREE.Mesh(new THREE.CylinderGeometry(0.065, 0.065, 0.23, 16), M.metal);
      hub.rotation.z = Math.PI / 2;
      pivot.add(hub);
    }
    parent.add(pivot);
    bikeWheels.push(pivot);
    return pivot;
  }

  function createFullBike() {
    const bike = new THREE.Group();
    bike.name = 'R6 procedural chase-view motorcycle';
    const blueFairing = mat(0x12659a, 0.36, 0.28);
    const blueDeep = mat(0x0d2d48, 0.42, 0.24);
    const redAccent = mat(0xc52836, 0.42, 0.2);
    const alloy = mat(0x9aa5aa, 0.36, 0.8);
    const engine = mat(0x424a4e, 0.58, 0.74);
    const seat = mat(0x111518, 0.88, 0.04);

    const rear = createBikeWheel(bike, 1.12);
    const frontSteer = new THREE.Group();
    frontSteer.position.set(0, 0, -1.13);
    bike.add(frontSteer);
    const front = createBikeWheel(frontSteer, 0);

    // Rear swingarm, frame trellis and compact inline-four engine.
    addRod(bike, [-0.18, 0.5, 0.94], [-0.18, 0.73, 0.05], 0.045, alloy, 8);
    addRod(bike, [0.18, 0.5, 0.94], [0.18, 0.73, 0.05], 0.045, alloy, 8);
    addRod(bike, [-0.18, 0.73, 0.05], [-0.2, 1.02, -0.62], 0.04, alloy, 8);
    addRod(bike, [0.18, 0.73, 0.05], [0.2, 1.02, -0.62], 0.04, alloy, 8);
    addMesh(bike, new THREE.BoxGeometry(0.48, 0.48, 0.54), engine, [0, 0.65, 0.02]);
    for (let i = 0; i < 7; i++) {
      addMesh(bike, new THREE.BoxGeometry(0.52, 0.025, 0.39), alloy, [0, 0.48 + i * 0.052, -0.02]);
    }
    addMesh(bike, new THREE.SphereGeometry(1, 18, 12), mat(0x555e62, 0.45, 0.68),
      [0, 0.74, 0.35], [0.3, 0.26, 0.25]);

    // Fuel tank, saddle and upswept tail.
    addMesh(bike, new THREE.SphereGeometry(1, 24, 16), blueFairing, [0, 1.11, 0.0], [0.36, 0.29, 0.54]);
    addMesh(bike, new THREE.CylinderGeometry(0.105, 0.105, 0.022, 20), alloy, [0, 1.405, 0.02]);
    addMesh(bike, new THREE.SphereGeometry(1, 18, 12), seat, [0, 1.02, 0.62], [0.29, 0.13, 0.48]);
    addMesh(bike, new THREE.SphereGeometry(1, 18, 12), blueDeep, [0, 1.04, 1.0], [0.3, 0.17, 0.34]);
    addMesh(bike, new THREE.SphereGeometry(1, 14, 10), redAccent, [0, 1.03, 1.31], [0.13, 0.08, 0.08]);

    // Front cowl, windscreen and fairing wings.
    addMesh(bike, new THREE.SphereGeometry(1, 24, 16), blueFairing, [0, 1.03, -0.87], [0.43, 0.37, 0.39]);
    addMesh(bike, new THREE.SphereGeometry(1, 18, 12), M.glass, [0, 1.37, -1.02], [0.27, 0.28, 0.11]);
    addMesh(bike, new THREE.BoxGeometry(0.42, 0.06, 0.09), M.black, [0, 0.83, -1.17]);
    for (const side of [-1, 1]) {
      addMesh(bike, new THREE.SphereGeometry(1, 18, 12), blueDeep,
        [side * 0.34, 0.73, -0.35], [0.18, 0.34, 0.63], [0, side * 0.12, side * -0.18]);
      addMesh(bike, new THREE.SphereGeometry(1, 14, 10), redAccent,
        [side * 0.39, 0.68, -0.4], [0.055, 0.12, 0.37]);
      // Front fork legs, clip-ons, mirrors and rearsets.
      addRod(frontSteer, [side * 0.2, 0.92, 0.02], [side * 0.17, 0.42, 0.12], 0.046, alloy, 10);
      addRod(frontSteer, [side * 0.17, 0.42, 0.12], [side * 0.17, 0.38, 0.03], 0.06, M.black, 10);
      addRod(bike, [side * 0.23, 1.23, -0.76], [side * 0.55, 1.22, -0.64], 0.025, M.metal, 8);
      addRod(bike, [side * 0.55, 1.22, -0.64], [side * 0.68, 1.32, -0.57], 0.016, M.black, 8);
      addMesh(bike, new THREE.BoxGeometry(0.21, 0.095, 0.07), M.black, [side * 0.68, 1.33, -0.57]);
      addRod(bike, [side * 0.22, 0.57, 0.55], [side * 0.39, 0.55, 0.74], 0.025, alloy, 8);
    }
    addRod(frontSteer, [-0.4, 1.0, -0.08], [0.4, 1.0, -0.08], 0.028, M.black, 10);
    addRod(frontSteer, [-0.42, 1.0, -0.08], [-0.64, 0.96, 0.02], 0.038, M.rubber, 10);
    addRod(frontSteer, [0.42, 1.0, -0.08], [0.64, 0.96, 0.02], 0.038, M.rubber, 10);

    // Exhaust canister and small front/rear lamps.
    const can = new THREE.Mesh(new THREE.CylinderGeometry(0.09, 0.13, 0.66, 14), mat(0x68757c, 0.34, 0.84));
    can.rotation.x = Math.PI / 2;
    can.position.set(0.32, 0.72, 0.68);
    bike.add(can);
    addMesh(bike, new THREE.SphereGeometry(0.11, 12, 8), M.lamp, [0, 0.91, -1.205], [1.4, 0.52, 0.34]);
    addMesh(bike, new THREE.BoxGeometry(0.17, 0.045, 0.035), redAccent, [0, 1.1, 1.32]);
    bike.visible = false;
    bike.userData.frontSteer = frontSteer;
    scene.add(bike);
    return { bike, frontSteer, front, rear };
  }

  // Small glTF 2.0 loader for this supplied asset. This avoids another CDN add-on
  // dependency while retaining the original GLTF hierarchy, materials and textures.
  async function loadR6Model() {
    const gltfUrl = new URL('./r6-model/yamaha_r6.gltf', document.baseURI);
    const response = await fetch(gltfUrl.href, { cache: 'force-cache' });
    if (!response.ok) throw new Error(`GLTF request failed: ${response.status}`);
    const doc = await response.json();
    if (!doc.asset || doc.asset.version !== '2.0') throw new Error('Unsupported glTF version.');

    // The supplied optimized glTF currently contains only the rear-brake and bike-stand
    // mesh nodes, not the complete R6 body. Do not replace the working procedural cockpit
    // with an almost-empty bike root. Keep the POV scene playable and report the limitation.
    const meshNodeCount = (doc.nodes || []).filter((node) => Number.isInteger(node.mesh)).length;
    const meshResourceCount = (doc.meshes || []).length;
    if (meshNodeCount < 5 || meshResourceCount < 5) {
      window.__R6_3D_INFO__ = {
        engine: 'Three.js r187', mode: 'mobile-low-power',
        modelStatus: `partial GLTF only (${meshNodeCount} mesh nodes / ${meshResourceCount} mesh resources); procedural R6 cockpit retained`,
        suppliedMeshNodes: meshNodeCount, suppliedMeshResources: meshResourceCount
      };
      console.warn('[R6 3D] Supplied GLTF is a partial parts export; retaining the procedural R6 cockpit.', window.__R6_3D_INFO__);
      return;
    }

    const bufferDef = doc.buffers && doc.buffers[0];
    if (!bufferDef || !bufferDef.uri) throw new Error('The model binary buffer is missing.');
    const binResponse = await fetch(new URL(bufferDef.uri, gltfUrl).href, { cache: 'force-cache' });
    if (!binResponse.ok) throw new Error(`Model buffer request failed: ${binResponse.status}`);
    const bin = await binResponse.arrayBuffer();
    if (bin.byteLength < bufferDef.byteLength) throw new Error('The model binary buffer is incomplete.');

    const componentInfo = {
      5120: { bytes: 1, Type: Int8Array, get: 'getInt8' },
      5121: { bytes: 1, Type: Uint8Array, get: 'getUint8' },
      5122: { bytes: 2, Type: Int16Array, get: 'getInt16' },
      5123: { bytes: 2, Type: Uint16Array, get: 'getUint16' },
      5125: { bytes: 4, Type: Uint32Array, get: 'getUint32' },
      5126: { bytes: 4, Type: Float32Array, get: 'getFloat32' }
    };
    const typeSize = { SCALAR: 1, VEC2: 2, VEC3: 3, VEC4: 4, MAT2: 4, MAT3: 9, MAT4: 16 };
    const dataView = new DataView(bin);
    function readAccessor(index) {
      const a = doc.accessors[index];
      if (!a || a.bufferView === undefined || a.sparse) throw new Error(`Unsupported or missing accessor ${index}.`);
      const view = doc.bufferViews[a.bufferView];
      const info = componentInfo[a.componentType];
      const itemSize = typeSize[a.type];
      if (!view || !info || !itemSize) throw new Error(`Invalid accessor ${index}.`);
      const count = a.count;
      const componentCount = count * itemSize;
      const start = (view.byteOffset || 0) + (a.byteOffset || 0);
      const stride = view.byteStride || info.bytes * itemSize;
      const packed = stride === info.bytes * itemSize;
      if (packed && start % info.bytes === 0 && !a.normalized) {
        return { array: new info.Type(bin, start, componentCount), itemSize, normalized: false };
      }
      const useFloat = !!a.normalized || a.componentType === 5126;
      const output = useFloat ? new Float32Array(componentCount) : new info.Type(componentCount);
      let k = 0;
      for (let i = 0; i < count; i++) {
        for (let c = 0; c < itemSize; c++) {
          const off = start + i * stride + c * info.bytes;
          let value = dataView[info.get](off, true);
          if (a.normalized && a.componentType !== 5126) {
            if (a.componentType === 5120) value = Math.max(value / 127, -1);
            else if (a.componentType === 5121) value /= 255;
            else if (a.componentType === 5122) value = Math.max(value / 32767, -1);
            else if (a.componentType === 5123) value /= 65535;
            else if (a.componentType === 5125) value /= 4294967295;
          }
          output[k++] = value;
        }
      }
      return { array: output, itemSize, normalized: false };
    }

    const textureLoader = new THREE.TextureLoader();
    textureLoader.setCrossOrigin('anonymous');
    const textureCache = new Map();
    function makeTexture(info, colorSpace) {
      if (!info || !doc.textures || !doc.textures[info.index]) return null;
      const def = doc.textures[info.index];
      const image = doc.images && doc.images[def.source];
      if (!image || !image.uri) return null;
      const cacheKey = `${def.source}:${colorSpace}:${info.texCoord || 0}`;
      if (textureCache.has(cacheKey)) return textureCache.get(cacheKey);
      const tex = textureLoader.load(new URL(image.uri, gltfUrl).href);
      tex.flipY = false;
      tex.colorSpace = colorSpace;
      tex.channel = Number(info.texCoord || 0);
      const sampler = def.sampler !== undefined && doc.samplers ? doc.samplers[def.sampler] : null;
      if (sampler) {
        const wrap = (n) => n === 10497 ? THREE.RepeatWrapping : n === 33648 ? THREE.MirroredRepeatWrapping : THREE.ClampToEdgeWrapping;
        const mag = (n) => n === 9728 ? THREE.NearestFilter : THREE.LinearFilter;
        const min = (n) => ({9728:THREE.NearestFilter,9729:THREE.LinearFilter,9984:THREE.NearestMipmapNearestFilter,9985:THREE.LinearMipmapNearestFilter,9986:THREE.NearestMipmapLinearFilter,9987:THREE.LinearMipmapLinearFilter}[n] || THREE.LinearMipmapLinearFilter);
        if (sampler.wrapS !== undefined) tex.wrapS = wrap(sampler.wrapS);
        if (sampler.wrapT !== undefined) tex.wrapT = wrap(sampler.wrapT);
        if (sampler.magFilter !== undefined) tex.magFilter = mag(sampler.magFilter);
        if (sampler.minFilter !== undefined) tex.minFilter = min(sampler.minFilter);
      }
      tex.anisotropy = Math.min(2, renderer.capabilities.getMaxAnisotropy());
      textureCache.set(cacheKey, tex);
      return tex;
    }

    const materials = (doc.materials || []).map((m) => {
      const pbr = m.pbrMetallicRoughness || {};
      const base = pbr.baseColorFactor || [1, 1, 1, 1];
      const mat = new THREE.MeshStandardMaterial({
        name: m.name || 'R6 material',
        color: new THREE.Color(base[0], base[1], base[2]),
        opacity: base[3] === undefined ? 1 : base[3],
        metalness: pbr.metallicFactor === undefined ? 1 : pbr.metallicFactor,
        roughness: pbr.roughnessFactor === undefined ? 1 : pbr.roughnessFactor,
        vertexColors: true,
        side: m.doubleSided ? THREE.DoubleSide : THREE.FrontSide
      });
      mat.map = makeTexture(pbr.baseColorTexture, THREE.SRGBColorSpace);
      const mr = makeTexture(pbr.metallicRoughnessTexture, THREE.NoColorSpace);
      if (mr) { mat.metalnessMap = mr; mat.roughnessMap = mr; }
      mat.normalMap = makeTexture(m.normalTexture, THREE.NoColorSpace);
      if (m.normalTexture && mat.normalMap && m.normalTexture.scale !== undefined) {
        mat.normalScale.set(m.normalTexture.scale, m.normalTexture.scale);
      }
      mat.emissiveMap = makeTexture(m.emissiveTexture, THREE.SRGBColorSpace);
      const emissive = m.emissiveFactor || [0, 0, 0];
      mat.emissive.setRGB(emissive[0], emissive[1], emissive[2]);
      if (m.alphaMode === 'BLEND') mat.transparent = true;
      if (m.alphaMode === 'MASK') mat.alphaTest = m.alphaCutoff === undefined ? 0.5 : m.alphaCutoff;
      mat.needsUpdate = true;
      return mat;
    });

    function buildGeometry(primitive) {
      const geometry = new THREE.BufferGeometry();
      const attrs = primitive.attributes || {};
      const names = {
        POSITION: 'position', NORMAL: 'normal', TANGENT: 'tangent',
        TEXCOORD_0: 'uv', TEXCOORD_1: 'uv1', TEXCOORD_2: 'uv2', TEXCOORD_3: 'uv3',
        COLOR_0: 'color', JOINTS_0: 'skinIndex', WEIGHTS_0: 'skinWeight'
      };
      for (const [gltfName, threeName] of Object.entries(names)) {
        if (attrs[gltfName] === undefined) continue;
        const data = readAccessor(attrs[gltfName]);
        geometry.setAttribute(threeName, new THREE.BufferAttribute(data.array, data.itemSize, false));
      }
      if (primitive.indices !== undefined) {
        const idx = readAccessor(primitive.indices);
        geometry.setIndex(new THREE.BufferAttribute(idx.array, 1));
      }
      if (!geometry.getAttribute('normal')) geometry.computeVertexNormals();
      geometry.computeBoundingSphere();
      return geometry;
    }

    function buildMesh(meshIndex) {
      const def = doc.meshes[meshIndex];
      const group = new THREE.Group();
      group.name = def.name || `R6 mesh ${meshIndex}`;
      for (const primitive of (def.primitives || [])) {
        if (primitive.mode !== undefined && primitive.mode !== 4) continue;
        const geometry = buildGeometry(primitive);
        const material = materials[primitive.material] || new THREE.MeshStandardMaterial({ color: 0x777777, roughness: 0.72, metalness: 0.15, vertexColors: true });
        const mesh = new THREE.Mesh(geometry, material);
        mesh.name = material.name || group.name;
        mesh.frustumCulled = true;
        const lowerName = String(material.name || '').toLowerCase();
        if (lowerName.includes('fronttyre') || lowerName.includes('backtyre')) {
          const bounds = new THREE.Box3().setFromBufferAttribute(geometry.getAttribute('position'));
          const center = bounds.getCenter(new THREE.Vector3());
          const size = bounds.getSize(new THREE.Vector3());
          const pivot = new THREE.Group();
          pivot.name = lowerName.includes('fronttyre') ? 'R6 front wheel rotor' : 'R6 rear wheel rotor';
          pivot.position.copy(center);
          geometry.translate(-center.x, -center.y, -center.z);
          pivot.add(mesh);
          group.add(pivot);
          wheelRotors.push({ pivot, radius: Math.max(size.x, size.y) * 0.5 });
        } else {
          group.add(mesh);
        }
      }
      return group;
    }

    const nodeDefs = doc.nodes || [];
    function buildNode(index) {
      const def = nodeDefs[index];
      const object = new THREE.Group();
      object.name = def.name || `R6 node ${index}`;
      if (def.matrix) {
        const matrix = new THREE.Matrix4().fromArray(def.matrix);
        matrix.decompose(object.position, object.quaternion, object.scale);
      } else {
        if (def.translation) object.position.fromArray(def.translation);
        if (def.rotation) object.quaternion.fromArray(def.rotation).normalize();
        if (def.scale) object.scale.fromArray(def.scale);
      }
      if (def.mesh !== undefined) object.add(buildMesh(def.mesh));
      for (const child of (def.children || [])) object.add(buildNode(child));
      return object;
    }

    const model = new THREE.Group();
    model.name = 'Yamaha YZF-R6 2021';
    const sceneDef = (doc.scenes || [])[doc.scene || 0];
    if (!sceneDef || !Array.isArray(sceneDef.nodes)) throw new Error('The glTF scene hierarchy is missing.');
    for (const nodeIndex of sceneDef.nodes) model.add(buildNode(nodeIndex));
    model.updateMatrixWorld(true);
    const bounds = new THREE.Box3().setFromObject(model);
    if (bounds.isEmpty()) throw new Error('The R6 model contains no visible geometry.');
    const center = bounds.getCenter(new THREE.Vector3());
    const dimensions = bounds.getSize(new THREE.Vector3());
    // The source model is Y-up and runs along X. Rotate its front (+X) toward the road (-Z).
    model.position.set(-center.x, -bounds.min.y, -center.z);
    const bikeRig = new THREE.Group();
    bikeRig.name = 'R6 riding model root';
    bikeRig.rotation.y = Math.PI / 2;
    bikeRig.position.set(0, 0, 1.18);
    bikeRig.add(model);
    scene.add(bikeRig);

    if (cockpitFallback) scene.remove(cockpitFallback);
    cockpit = bikeRig;
    camera.position.set(0, 1.27, 1.55);
    camera.lookAt(0, 1.0, -18);
    window.__R6_3D_INFO__ = {
      engine: 'Three.js r187', mode: 'mobile-low-power', modelStatus: 'Yamaha YZF-R6 GLTF loaded', meshNodes: meshNodeCount,
      meshes: (doc.meshes || []).length, primitives: (doc.meshes || []).reduce((n, x) => n + (x.primitives || []).length, 0),
      materials: materials.length, sizeMetersApprox: [dimensions.x, dimensions.y, dimensions.z].map(v => Number(v.toFixed(2)))
    };
    console.info('[R6 3D] Yamaha YZF-R6 model loaded.', window.__R6_3D_INFO__);
  }

  function init() {
    scene = new THREE.Scene();
    scene.background = new THREE.Color(0x9bb6c8);
    scene.fog = new THREE.Fog(0x9bb6c8, 75, 310);

    camera = new THREE.PerspectiveCamera(73, 1, 0.08, 380);
    camera.position.set(0, 1.07, 3.25);
    camera.lookAt(0, 0.95, -18);

    renderer = new THREE.WebGLRenderer({
      canvas,
      alpha: false,
      antialias: !mobile,
      powerPreference: 'low-power',
      depth: true,
      stencil: false,
      failIfMajorPerformanceCaveat: false
    });
    // A conservative DPR cap limits GPU fill-rate and texture pressure on iPhone/Android.
    renderer.setPixelRatio(Math.min(devicePixelRatio || 1, mobile ? 1.1 : 1.5));
    renderer.outputColorSpace = THREE.SRGBColorSpace;
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 1.08;
    renderer.shadowMap.enabled = false;

    scene.add(new THREE.HemisphereLight(0xe5f1f6, 0x59614e, 1.18));
    const sun = new THREE.DirectionalLight(0xfff0d8, 1.45);
    sun.position.set(-28, 45, 24);
    scene.add(sun);
    const fill = new THREE.DirectionalLight(0x9dc9e5, 0.38);
    fill.position.set(25, 12, -45);
    scene.add(fill);

    createRoad();
    createTraffic();
    createRaceOpponents();
    createCockpit();
    cockpitFallback = cockpit;
    const bikeRig = createFullBike();
    fullBike = bikeRig.bike;
    resize();
    window.__R6_3D_ACTIVE__ = true;
    window.__R6_3D_INFO__ = { engine: 'Three.js r187', mode: 'mobile-low-power', modelStatus: '3D road + procedural R6 cockpit; checking supplied GLTF', trafficVehicles: trafficVehicles.length };
    canvas.classList.add('isReady');
    canvas.setAttribute('aria-label', 'ฉากขับขี่สามมิติ Yamaha YZF-R6');
    setupRideUI();
    // Inspect the supplied glTF without blocking the first frame; partial exports are rejected.
    loadR6Model().catch((error) => {
      window.__R6_3D_INFO__ = { engine: 'Three.js r187', mode: 'mobile-low-power', modelStatus: 'procedural cockpit fallback' };
      console.warn('[R6 3D] R6 model could not be loaded; keeping the safe fallback cockpit.', error);
    });

    canvas.addEventListener('webglcontextlost', onContextLost, false);
    window.addEventListener('resize', resize, { passive: true });
    window.addEventListener('orientationchange', resize, { passive: true });
    if (typeof ResizeObserver !== 'undefined') {
      resizeObserver = new ResizeObserver(resize);
      resizeObserver.observe(host);
    }
    document.addEventListener('visibilitychange', onVisibility);
    raf = requestAnimationFrame(render);
  }

  function setupRideUI() {
    const viewButton = document.getElementById('r6ViewToggle');
    const lapButton = document.getElementById('r6LapButton');
    const lapStatus = document.getElementById('r6LapStatus');
    const lapFill = document.getElementById('r6LapFill');
    const bestNode = document.getElementById('r6BestLap');
    const trafficButton = document.getElementById('r6TrafficToggle');
    const raceButton = document.getElementById('r6RaceButton');
    const raceStatus = document.getElementById('r6RaceStatus');
    if (!viewButton || !lapButton || !lapStatus) return;
    viewButton.hidden = false;
    lapButton.hidden = false;
    if (trafficButton) {
      trafficButton.hidden = false;
      trafficButton.setAttribute('aria-pressed', 'true');
      trafficButton.addEventListener('click', () => setAmbientTrafficEnabled(!trafficState.enabled));
    }
    try {
      const best = Number(localStorage.getItem(LAP_KEY));
      if (Number.isFinite(best) && best > 0) lapRun.best = best;
    } catch (_) {}
    const fmt = (seconds) => `${Math.floor(seconds / 60)}:${(seconds % 60).toFixed(2).padStart(5, '0')}`;
    const refreshBest = () => {
      if (bestNode) bestNode.textContent = lapRun.best === null ? 'BEST —' : `BEST ${fmt(lapRun.best)}`;
    };
    refreshBest();
    viewButton.addEventListener('click', () => {
      viewMode = viewMode === 'pov' ? 'chase' : 'pov';
      viewButton.textContent = viewMode === 'pov' ? 'มุมมอง: POV' : 'มุมมอง: CHASE';
      viewButton.setAttribute('aria-pressed', String(viewMode === 'chase'));
    });
    lapButton.addEventListener('click', () => {
      if (raceRun.state === 'armed' || raceRun.state === 'running') {
        lapStatus.textContent = 'กำลังแข่งอยู่: จับเวลารอบเดี่ยวไม่ได้';
        return;
      }
      if (lapRun.state === 'armed' || lapRun.state === 'running') {
        lapRun.state = 'idle';
        lapRun.elapsed = 0;
        lapStatus.textContent = 'ยกเลิกการจับเวลาแล้ว';
        lapButton.textContent = 'เริ่มจับเวลา 1 รอบ';
        if (lapFill) lapFill.style.width = '0%';
        return;
      }
      lapRun.state = 'armed';
      lapRun.startDistance = 0;
      lapRun.startTime = 0;
      lapRun.elapsed = 0;
      lapStatus.textContent = 'พร้อมแล้ว: สตาร์ทเครื่องและออกตัวเพื่อเริ่มจับเวลา';
      lapButton.textContent = 'ยกเลิก';
      if (lapFill) lapFill.style.width = '0%';
    });
    if (raceButton && raceStatus) {
      raceButton.hidden = false;
      raceButton.addEventListener('click', () => {
        if (raceRun.state === 'armed' || raceRun.state === 'running') {
          raceRun.state = 'idle';
          raceOpponents.forEach((rival) => { rival.object.visible = false; });
          restoreAmbientTraffic();
          raceStatus.hidden = true;
          raceStatus.textContent = '';
          raceButton.textContent = 'แข่ง 3 รอบ';
          lapStatus.textContent = 'ยกเลิกการแข่งขันแล้ว';
          if (lapFill) lapFill.style.width = '0%';
          if (window.__R6_RACE_INFO__) window.__R6_RACE_INFO__.state = 'idle';
          return;
        }
        lapRun.state = 'idle';
        lapButton.textContent = 'เริ่มจับเวลา 1 รอบ';
        raceRun.state = 'armed';
        raceRun.startDistance = 0;
        raceRun.startTime = 0;
        raceRun.elapsed = 0;
        raceRun.finishPosition = null;
        raceRun.contactCount = 0;
        raceRun.lastContactAt = -Infinity;
        raceRun.lastContactOpponent = null;
        raceOpponents.forEach((rival) => {
          rival.progress = rival.startOffset;
          rival.speed = rival.baseSpeed * 0.72;
          rival.targetLane = rival.homeLane;
          rival.drivingState = 'cruise';
          rival.passes = 0;
          rival.yields = 0;
          rival.hitCooldown = 0;
          rival.contactTimer = 0;
          rival.contactCount = 0;
          rival.laneCooldown = 0.8 + (rival.paint % 3) * 0.35;
          rival.object.visible = true;
        });
        raceRun.restoreTraffic = trafficState.enabled;
        setAmbientTrafficEnabled(false);
        raceStatus.hidden = false;
        raceStatus.textContent = 'เตรียมแข่ง 3 รอบ • สตาร์ทเครื่องแล้วออกตัว';
        raceButton.textContent = 'ยกเลิกแข่ง';
        lapStatus.textContent = 'RACE SESSION • 3 LAPS';
        if (lapFill) lapFill.style.width = '0%';
        if (window.__R6_RACE_INFO__) {
          window.__R6_RACE_INFO__.state = 'armed';
          window.__R6_RACE_INFO__.contacts = 0;
          window.__R6_RACE_INFO__.lastContactOpponent = null;
        }
      });
    }
    window.__R6_LAP_UI__ = { lapStatus, lapFill, lapButton, bestNode, refreshBest, fmt, raceButton, raceStatus };
  }

  function resize() {
    if (!renderer || disposed) return;
    const rect = host.getBoundingClientRect();
    const width = Math.max(1, Math.floor(rect.width));
    const height = Math.max(1, Math.floor(rect.height));
    if (width < 4 || height < 4) return;
    renderer.setSize(width, height, false);
    camera.aspect = width / height;
    camera.updateProjectionMatrix();
  }

  function onVisibility() {
    last = 0;
    if (document.visibilityState !== 'visible') {
      cancelAnimationFrame(raf);
      raf = 0;
      return;
    }
    if (!disposed) {
      cancelAnimationFrame(raf);
      raf = requestAnimationFrame(render);
    }
  }

  function onContextLost(event) {
    event.preventDefault();
    window.__R6_3D_ACTIVE__ = false;
    canvas.classList.remove('isReady');
    console.warn('[R6 3D] WebGL context lost; switched to original Canvas 2D POV.');
  }

  function render(now) {
    if (disposed || document.visibilityState !== 'visible') { raf = 0; return; }
    raf = requestAnimationFrame(render);
    const rect = host.getBoundingClientRect();
    if (rect.width < 4 || rect.height < 4) return;

    const rawDt = last ? (now - last) / 1000 : 1 / 60;
    const dt = Math.min(0.05, Math.max(0.001, rawDt));
    last = now;
    const sim = window.__R6_SIM__ || {};
    const speed = Math.max(0, Math.min(115, Number(sim.roadSpeed ?? (Number(sim.speed) / 3.6)) || 0));
    const distance = speed * dt;

    for (const rotor of wheelRotors) rotor.pivot.rotation.z -= distance / Math.max(0.18, rotor.radius);
    for (const obj of moving) {
      let pathZ = (Number(obj.userData.pathZ) || 0) + distance;
      if (pathZ > 20) pathZ -= loopLength;
      obj.userData.pathZ = pathZ;
      const p = roadPoint(pathZ, Number(obj.userData.roadOffset) || 0);
      obj.position.x = p.x;
      obj.position.z = p.z;
      obj.rotation.y = roadYawAt(pathZ);
    }
    if (centerMarkInstances) {
      const matrix = new THREE.Matrix4();
      const position = new THREE.Vector3();
      const quaternion = new THREE.Quaternion();
      const scale = new THREE.Vector3(1, 1, 1);
      for (let i = 0; i < centerMarkPaths.length; i++) {
        let pathZ = centerMarkPaths[i] + distance;
        if (pathZ > 20) pathZ -= loopLength;
        centerMarkPaths[i] = pathZ;
        const p = roadPoint(pathZ, 0);
        position.set(p.x, -0.008, p.z);
        quaternion.setFromEuler(new THREE.Euler(0, roadYawAt(pathZ), 0));
        matrix.compose(position, quaternion, scale);
        centerMarkInstances.setMatrixAt(i, matrix);
      }
      centerMarkInstances.instanceMatrix.needsUpdate = true;
    }

    // AI traffic runs on the same looping road coordinate as the player. Relative speed
    // determines closing distance, so a faster player catches traffic while faster AI can pass.
    if (trafficState.enabled) {
      const playerLateral = Math.max(-4.45, Math.min(4.45, Number(sim.lateral) || 0));
      for (const item of trafficVehicles) {
        const relativeSpeed = speed - item.speed;
        item.pathZ = (Number(item.pathZ) || 0) + relativeSpeed * dt;
        if (item.pathZ > 18) item.pathZ -= loopLength;
        if (item.pathZ < -loopLength + 18) item.pathZ += loopLength;

        // Basic lane-keeping and overtaking logic: an AI checks for a slower vehicle
        // ahead in its lane, then moves smoothly to the opposite lane only when clear.
        item.laneCooldown = Math.max(0, item.laneCooldown - dt);
        if (item.laneCooldown <= 0) {
          const laneOptions = [-2.45, 2.45];
          const blockedAhead = trafficVehicles.some((other) => other !== item &&
            Math.abs(other.lane - item.lane) < 0.8 &&
            other.pathZ < item.pathZ && other.pathZ > item.pathZ - 18 &&
            other.speed < item.speed - 0.6);
          if (blockedAhead) {
            const alternate = laneOptions.find((lane) => Math.abs(lane - item.lane) > 1.5 &&
              !trafficVehicles.some((other) => other !== item && Math.abs(other.lane - lane) < 0.85 &&
                Math.abs(other.pathZ - item.pathZ) < 22));
            if (alternate !== undefined) item.targetLane = alternate;
          } else if (item.targetLane !== item.lane &&
            !trafficVehicles.some((other) => other !== item && Math.abs(other.lane - item.targetLane) < 0.85 &&
              Math.abs(other.pathZ - item.pathZ) < 14)) {
            item.targetLane = item.lane < 0 ? -2.45 : 2.45;
          }
          item.laneCooldown = 2.2 + (item.index % 3) * 0.8;
        }
        item.lane += (item.targetLane - item.lane) * Math.min(1, dt * 0.42);
        const point = roadPoint(item.pathZ, item.lane);
        item.object.position.set(point.x, 0, point.z);
        item.object.rotation.y = roadYawAt(item.pathZ);
        if (item.object.userData.wheels) {
          const spin = item.speed * dt / 0.32;
          item.object.userData.wheels.forEach((wheel) => { wheel.rotation.x -= spin; });
        }
        item.cooldown = Math.max(0, item.cooldown - dt);
        const longitudinalGap = Math.abs(item.pathZ);
        const lateralGap = Math.abs(playerLateral - item.lane);
        const sideLimit = item.bike ? 0.68 : 1.08;
        const frontLimit = item.bike ? 1.45 : 2.0;
        if (item.cooldown <= 0 && longitudinalGap < frontLimit && lateralGap < sideLimit) {
          const relative = Math.abs(speed - item.speed);
          const severity = Math.max(0.15, Math.min(1, relative / 28));
          const nowMs = now;
          if (nowMs - trafficState.lastHitAt > 1200) {
            trafficState.lastHitAt = nowMs;
            trafficState.hits += 1;
            item.cooldown = 3.0;
            item.pathZ = -210 - item.index * 18;
            if (typeof window.__R6_ON_COLLISION__ === 'function') {
              window.__R6_ON_COLLISION__({ severity, relativeSpeed: relative, vehicle: item.bike ? 'motorcycle' : 'car' });
            }
            if (window.__R6_TRAFFIC_INFO__) window.__R6_TRAFFIC_INFO__.collisions = trafficState.hits;
          }
        }
      }
    }

    const steerInput = Math.max(-1, Math.min(1, Number(sim.steer ?? sim.lean) || 0));
    steering += (steerInput - steering) * Math.min(1, dt * 6.5);
    const speedFactor = Math.min(1, speed / 14);
    const turnView = steering * speedFactor;
    const lateral = Math.max(-4.45, Math.min(4.45, Number(sim.lateral) || 0));
    const pitch = Math.max(-1.2, Math.min(1.2, Number(sim.gLong ?? sim.accel) || 0));
    const brake = Math.max(0, Math.min(1, Number(sim.brake) || 0));
    const rearSlip = Math.max(0, Math.min(1, Number(sim.rearSlip) || 0));
    const tractionCut = Math.max(0, Math.min(1, Number(sim.tractionCut) || 0));
    // Convert the steering command into an approximate yaw rate, then derive lateral G
    // and the corresponding equilibrium lean angle: tan(theta) = a_lat / g.
    // This is a visual response driven by the existing vehicle simulation, not a second physics model.
    const yawRate = steering * 0.72 * (speed / Math.max(7, speed + 7));
    const lateralG = Math.max(-0.85, Math.min(0.85, (speed * yawRate) / 9.80665));
    const leanTarget = Math.atan(lateralG);
    leanAngle += (leanTarget - leanAngle) * Math.min(1, dt * (speed > 18 ? 5.0 : 7.0));
    const pitchTarget = Math.max(-0.065, Math.min(0.085, -pitch * 0.045 + brake * 0.018));
    chassisPitch += (pitchTarget - chassisPitch) * Math.min(1, dt * 5.5);
    const vibration = sim.run ? Math.min(1, (Number(sim.rpm) || 0) / 15000) : 0;

    cockpit.visible = viewMode === 'pov';
    if (fullBike) {
      fullBike.visible = viewMode === 'chase';
      fullBike.position.x += (lateral - fullBike.position.x) * Math.min(1, dt * 5.5);
      fullBike.rotation.z += (-leanAngle - fullBike.rotation.z) * Math.min(1, dt * 4.5);
      const frontDive = brake * 0.022 + Math.max(0, -pitch) * 0.018;
      const rearSquat = Math.max(0, pitch) * 0.022;
      fullBike.position.y += ((-frontDive * 0.35 - rearSquat * 0.25 + Math.sin(now * 0.018) * vibration * 0.003) - fullBike.position.y) * Math.min(1, dt * 8);
      fullBike.rotation.x += (chassisPitch - fullBike.rotation.x) * Math.min(1, dt * 5.5);
      fullBike.rotation.y = roadYawAt(0) + steering * 0.075;
      const wheelSpin = distance / 0.355;
      if (bikeWheels[0]) bikeWheels[0].rotation.x -= wheelSpin;
      if (bikeWheels[1]) bikeWheels[1].rotation.x -= wheelSpin * (1 + rearSlip * 0.55);
      if (fullBike.userData.frontSteer) fullBike.userData.frontSteer.rotation.y = steering * 0.42;
    }
    cockpit.rotation.z += (-leanAngle * 0.68 - cockpit.rotation.z) * Math.min(1, dt * 5.5);
    cockpit.rotation.y += (steering * 0.075 - cockpit.rotation.y) * Math.min(1, dt * 6);
    cockpit.position.x += (lateral - leanAngle * 0.055 - cockpit.position.x) * Math.min(1, dt * 4.5);
    cockpit.rotation.x += (chassisPitch - cockpit.rotation.x) * Math.min(1, dt * 4);
    cockpit.position.y = Math.sin(now * 0.018) * vibration * 0.0025;

    if (viewMode === 'pov') {
      camera.position.x += (lateral + turnView * 0.15 - camera.position.x) * Math.min(1, dt * 4.5);
      camera.position.y = 1.07 + Math.sin(now * 0.012) * vibration * 0.0018;
      camera.position.z += (3.25 - camera.position.z) * Math.min(1, dt * 4.5);
      const ahead = roadPoint(-18, lateral + turnView * 0.8);
      camera.lookAt(ahead.x, 0.95, ahead.z);
      camera.rotation.z = -leanAngle * 0.16;
    } else {
      camera.position.x += (lateral + 0.35 - camera.position.x) * Math.min(1, dt * 3.2);
      camera.position.y += (2.35 - camera.position.y) * Math.min(1, dt * 3.2);
      camera.position.z += (5.8 - camera.position.z) * Math.min(1, dt * 3.2);
      camera.lookAt(lateral, 0.82, -1.8);
      camera.rotation.z = -leanAngle * 0.12;
    }

    const leanNode = document.getElementById('r6LeanValue');
    const gNode = document.getElementById('r6LatGValue');
    const slipNode = document.getElementById('r6SlipValue');
    const gripNode = document.getElementById('r6GripState');
    if (leanNode) leanNode.textContent = `${Math.round(leanAngle * 180 / Math.PI)}°`;
    if (gNode) gNode.textContent = lateralG.toFixed(2);
    if (slipNode) slipNode.textContent = `${Math.round(rearSlip * 100)}%`;
    if (gripNode) {
      const state = rearSlip > 0.22 ? 'grip-slip' : (Math.abs(lateralG) > 0.68 || tractionCut > 0.08 ? 'grip-limit' : 'grip-ok');
      gripNode.className = state;
      gripNode.textContent = state === 'grip-slip' ? 'REAR TYRE SLIP' : state === 'grip-limit' ? 'GRIP LIMIT / TC' : 'GRIP NORMAL';
    }

    // Race Session uses the simulator odometer as the single source of player distance.
    const ui = window.__R6_LAP_UI__;
    if (ui) {
      const totalDistance = Math.max(0, Number(sim.distance) || 0);
      if (raceRun.state === 'armed' && sim.run && speed > 0.6) {
        raceRun.state = 'running';
        raceRun.startDistance = totalDistance;
        raceRun.startTime = now;
        raceRun.elapsed = 0;
        if (window.__R6_RACE_INFO__) window.__R6_RACE_INFO__.state = 'running';
      }

      if (raceRun.state === 'armed' || raceRun.state === 'running' || raceRun.state === 'done') {
        const playerRaceDistance = raceRun.state === 'armed' ? 0 : Math.max(0, totalDistance - raceRun.startDistance);
        const raceLength = loopLength * RACE_LAPS;
        if (raceRun.state === 'running') {
          raceRun.elapsed = Math.max(0, (now - raceRun.startTime) / 1000);
          for (const rival of raceOpponents) {
            const relative = playerRaceDistance - rival.progress;
            const pathZ = wrapLoopDelta(relative);
            rival.hitCooldown = Math.max(0, rival.hitCooldown - dt);
            rival.contactTimer = Math.max(0, rival.contactTimer - dt);
            const curveRate = Math.abs(roadYawAt(pathZ - 7) - roadYawAt(pathZ + 7)) / 14;
            const playerPace = Math.max(0, speed - 29) * 0.18;
            const targetSpeed = Math.max(22, Math.min(39, rival.baseSpeed + playerPace - Math.min(3.8, curveRate * 180)));
            rival.speed += Math.max(-5.5 * dt, Math.min(3.1 * dt, targetSpeed - rival.speed));
            rival.progress += rival.speed * dt;
            rival.laneCooldown -= dt;
            if (rival.contactTimer > 0) {
              // Hold the evasive line briefly after a contact event.
              rival.laneCooldown = Math.max(rival.laneCooldown, 0.12);
            } else if (rival.laneCooldown <= 0) {
              // Race-line planner: avoid a rival or the player before changing lanes.
              // The player shares the centre lane coordinate exposed by the existing ride simulation.
              const laneChoices = [-2.55, 0, 2.55];
              const playerGap = wrapLoopDelta(playerRaceDistance - rival.progress);
              const playerNear = Math.abs(playerGap) < 26;
              const playerInLane = playerNear && Math.abs(lateral - rival.lane) < 1.55;
              const rivalAhead = playerGap < 0;
              let desiredLane = rival.homeLane;
              rival.drivingState = 'cruise';

              if (playerInLane) {
                const alternatives = laneChoices.filter((lane) => Math.abs(lane - rival.lane) > 1.8);
                const safeAlternatives = alternatives.filter((lane) =>
                  raceOpponents.every((other) => other === rival ||
                    Math.abs(other.progress - rival.progress) > 13 || Math.abs(other.targetLane - lane) > 1.35)
                );
                if (safeAlternatives.length) {
                  desiredLane = safeAlternatives.reduce((best, lane) =>
                    Math.abs(lane - rival.homeLane) < Math.abs(best - rival.homeLane) ? lane : best,
                    safeAlternatives[0]);
                  rival.drivingState = rivalAhead ? 'yielding' : 'attacking';
                  if (rivalAhead) rival.yields += 1; else rival.passes += 1;
                } else {
                  rival.drivingState = 'holding-line';
                }
              } else {
                const blocked = raceOpponents.some((other) => other !== rival &&
                  Math.abs(other.progress - rival.progress) < 17 && Math.abs(other.targetLane - rival.homeLane) < 1.25);
                if (blocked) {
                  const alternatives = laneChoices.filter((lane) => Math.abs(lane - rival.lane) > 1.8 &&
                    raceOpponents.every((other) => other === rival || Math.abs(other.progress - rival.progress) > 13 || Math.abs(other.targetLane - lane) > 1.35));
                  if (alternatives.length) {
                    desiredLane = alternatives[0];
                    rival.drivingState = 'overtaking';
                    rival.passes += 1;
                  }
                }
              }
              rival.targetLane = desiredLane;
              rival.laneCooldown = 0.65 + (rival.paint % 3) * 0.22;
            }
            rival.lane += (rival.targetLane - rival.lane) * Math.min(1, dt * 0.82);
            const rivalPoint = roadPoint(pathZ, rival.lane);
            rival.object.position.set(rivalPoint.x, 0, rivalPoint.z);
            rival.object.rotation.y = roadYawAt(pathZ);
            rival.object.rotation.z += (Math.max(-0.22, Math.min(0.22, (roadYawAt(pathZ - 2) - roadYawAt(pathZ + 2)) * 1.8)) - rival.object.rotation.z) * Math.min(1, dt * 3.5);
            if (rival.object.userData.wheels) {
              const spin = rival.speed * dt / 0.32;
              rival.object.userData.wheels.forEach((wheel) => { wheel.rotation.x -= spin; });
            }

            // Player-versus-rival contact uses the same wrapped circuit coordinate as rendering.
            // A cooldown prevents repeated impacts while two bikes are separating.
            const playerLateralNow = Math.max(-4.45, Math.min(4.45, Number(sim.lateral) || 0));
            const lateralGap = Math.abs(playerLateralNow - rival.lane);
            if (rival.hitCooldown <= 0 &&
                now - raceRun.lastContactAt >= RACE_CONTACT.globalCooldownMs &&
                Math.abs(pathZ) < RACE_CONTACT.longitudinal &&
                lateralGap < RACE_CONTACT.lateral) {
              const relativeSpeed = Math.abs(speed - rival.speed);
              const overlap = 1 - Math.min(1, lateralGap / RACE_CONTACT.lateral);
              const severity = Math.max(0.20, Math.min(0.68, 0.24 + relativeSpeed / 72 + overlap * 0.12));
              raceRun.contactCount += 1;
              raceRun.lastContactAt = now;
              raceRun.lastContactOpponent = rival.name;
              rival.contactCount += 1;
              rival.hitCooldown = RACE_CONTACT.opponentCooldown;
              rival.contactTimer = 1.45;
              rival.drivingState = 'contact';
              rival.speed = Math.max(18, rival.speed - (1.1 + severity * 2.0));

              const escapeOrder = rival.lane <= playerLateralNow ? [2.55, 0, -2.55] : [-2.55, 0, 2.55];
              const escapeLane = escapeOrder.find((lane) => Math.abs(lane - rival.lane) > 1.1 &&
                raceOpponents.every((other) => other === rival ||
                  Math.abs(wrapLoopDelta(other.progress - rival.progress)) > 9 ||
                  Math.abs(other.targetLane - lane) > 1.35));
              if (escapeLane !== undefined) rival.targetLane = escapeLane;
              rival.laneCooldown = 1.5;

              if (typeof window.__R6_ON_COLLISION__ === 'function') {
                window.__R6_ON_COLLISION__({
                  severity, relativeSpeed, vehicle: 'motorcycle', source: 'race-opponent',
                  opponent: rival.name, impact: pathZ >= 0 ? 'player-ahead' : 'player-behind'
                });
              }
            }
          }
        } else {
          for (const rival of raceOpponents) {
            const relative = playerRaceDistance - rival.progress;
            const pathZ = wrapLoopDelta(relative);
            const rivalPoint = roadPoint(pathZ, rival.lane);
            rival.object.position.set(rivalPoint.x, 0, rivalPoint.z);
            rival.object.rotation.y = roadYawAt(pathZ);
          }
        }
        const position = 1 + raceOpponents.filter((rival) => rival.progress > playerRaceDistance).length;
        const lapNumber = Math.min(RACE_LAPS, Math.floor(playerRaceDistance / loopLength) + 1);
        const leaderProgress = Math.max(0, ...raceOpponents.map((rival) => rival.progress));
        const gap = Math.abs(leaderProgress - playerRaceDistance);
        if (window.__R6_RACE_INFO__) {
          window.__R6_RACE_INFO__.state = raceRun.state;
          window.__R6_RACE_INFO__.position = raceRun.state === 'done' ? raceRun.finishPosition : position;
          window.__R6_RACE_INFO__.playerDistance = playerRaceDistance;
          window.__R6_RACE_INFO__.opponents = raceOpponents.length;
          window.__R6_RACE_INFO__.opponentStates = raceOpponents.map((rival) => ({
            name: rival.name, state: rival.drivingState, progress: Math.max(0, rival.progress),
            passes: rival.passes, yields: rival.yields, contacts: rival.contactCount
          }));
          window.__R6_RACE_INFO__.contacts = raceRun.contactCount;
          window.__R6_RACE_INFO__.lastContactOpponent = raceRun.lastContactOpponent;
        }
        if (raceRun.state === 'armed') {
          ui.raceStatus.textContent = sim.run ? 'พร้อมออกตัว • 3 รอบ' : 'รอสตาร์ทเครื่องยนต์ • 3 รอบ';
        } else if (raceRun.state === 'running') {
          const gapText = position === 1 ? `นำ ${gap.toFixed(0)} ม.` : `ตาม ${gap.toFixed(0)} ม.`;
          const contactTag = now - raceRun.lastContactAt < 1800 ? ' • CONTACT!' : '';
          ui.raceStatus.textContent = `รอบ ${lapNumber}/${RACE_LAPS} • P${position}/4 • ${gapText}${contactTag}`;
          if (ui.lapFill) ui.lapFill.style.width = `${Math.min(100, playerRaceDistance / raceLength * 100)}%`;
          if (playerRaceDistance >= raceLength) {
            raceRun.state = 'done';
            const finalPosition = 1 + raceOpponents.filter((rival) => rival.progress > raceLength).length;
            raceRun.finishPosition = finalPosition;
            ui.raceStatus.textContent = `FINISH • P${finalPosition}/4 • ${ui.fmt(raceRun.elapsed)}`;
            ui.raceButton.textContent = 'แข่งใหม่ 3 รอบ';
            restoreAmbientTraffic();
            if (ui.lapFill) ui.lapFill.style.width = '100%';
            if (window.__R6_RACE_INFO__) {
              window.__R6_RACE_INFO__.state = 'done';
              window.__R6_RACE_INFO__.position = finalPosition;
              window.__R6_RACE_INFO__.elapsed = raceRun.elapsed;
            }
          }
        }
      }

      if (lapRun.state === 'armed' && raceRun.state !== 'armed' && raceRun.state !== 'running' && sim.run && speed > 0.6) {
        lapRun.state = 'running';
        lapRun.startDistance = totalDistance;
        lapRun.startTime = now;
        lapRun.elapsed = 0;
        ui.lapStatus.textContent = 'รอบ 1: กำลังจับเวลา';
      }
      if (lapRun.state === 'running') {
        const doneDistance = Math.max(0, totalDistance - lapRun.startDistance);
        lapRun.elapsed = Math.max(0, (now - lapRun.startTime) / 1000);
        if (ui.lapFill) ui.lapFill.style.width = `${Math.min(100, doneDistance / loopLength * 100)}%`;
        ui.lapStatus.textContent = `รอบ 1 · ${doneDistance.toFixed(0)} / ${loopLength} ม. · ${ui.fmt(lapRun.elapsed)}`;
        if (doneDistance >= loopLength) {
          lapRun.state = 'done';
          const isNewBest = lapRun.best === null || lapRun.elapsed < lapRun.best;
          if (isNewBest) {
            lapRun.best = lapRun.elapsed;
            try { localStorage.setItem(LAP_KEY, String(lapRun.best)); } catch (_) {}
            ui.refreshBest();
          }
          ui.lapStatus.textContent = `จบรอบแล้ว: ${ui.fmt(lapRun.elapsed)}${isNewBest ? ' · สถิติใหม่' : ''}`;
          ui.lapButton.textContent = 'เริ่มรอบใหม่';
          if (ui.lapFill) ui.lapFill.style.width = '100%';
        }
      } else if (lapRun.state === 'armed' && uiTick++ % 30 === 0) {
        ui.lapStatus.textContent = sim.run ? 'พร้อม: ออกตัวเพื่อเริ่มจับเวลา' : 'รอสตาร์ทเครื่องยนต์';
      }
    }
    renderer.render(scene, camera);
  }

  try {
    init();
  } catch (error) {
    window.__R6_3D_ACTIVE__ = false;
    canvas.classList.remove('isReady');
    console.error('[R6 3D] Initialization failed; original Canvas 2D POV will remain active.', error);
  }
})();
