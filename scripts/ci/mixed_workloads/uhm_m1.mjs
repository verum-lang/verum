// UHM M1 workload (SYNARC-Omega paper v2.2, gate M1) — JS/Bun reference port.
// Replays the exact computation of uhm_core/src/main.vr:
// LCG (a=1103515245, c=12345, m=2^31, seed=20260710), 10,000 states,
// 7x7 complex Cholesky density matrices, all invariants, t<500 discrete
// Fano cycle & t%100==0 continuous channel checks, 3 ORACLE lines and
// 7 CHECKSUM aggregates verified by uhm_core/oracle/m1_oracle.py.

const N_STATES = 10000;
const EPS = 1e-12;
const E_AXIS = 4;
const FANO_CONTRACTION = 1.0 / 3.0;

function clampf(x, lo, hi) {
  return x < lo ? lo : x > hi ? hi : x;
}

function softplus(x) {
  return x > 20.0 ? x : Math.log(1.0 + Math.exp(x));
}

function fromCholesky(params) {
  const lRe = new Float64Array(49);
  const lIm = new Float64Array(49);
  for (let i = 0; i < 7; i++) {
    lRe[i * 7 + i] = softplus(params[i]);
  }
  let idx = 7;
  for (let i = 1; i < 7; i++) {
    for (let j = 0; j < i; j++) {
      lRe[i * 7 + j] = params[idx];
      lIm[i * 7 + j] = params[idx + 21];
      idx += 1;
    }
  }
  const gRe = new Float64Array(49);
  const gIm = new Float64Array(49);
  for (let i = 0; i < 7; i++) {
    for (let j = 0; j < 7; j++) {
      let sRe = 0.0;
      let sIm = 0.0;
      for (let k = 0; k < 7; k++) {
        const aRe = lRe[i * 7 + k];
        const aIm = lIm[i * 7 + k];
        const bRe = lRe[j * 7 + k];
        const bIm = lIm[j * 7 + k];
        sRe += aRe * bRe + aIm * bIm;
        sIm += aIm * bRe - aRe * bIm;
      }
      gRe[i * 7 + j] = sRe;
      gIm[i * 7 + j] = sIm;
    }
  }
  let tr = 0.0;
  for (let i = 0; i < 7; i++) {
    tr += gRe[i * 7 + i];
  }
  const inv = 1.0 / tr;
  for (let x = 0; x < 49; x++) {
    gRe[x] *= inv;
    gIm[x] *= inv;
  }
  return { re: gRe, im: gIm };
}

function trace(rho) {
  let tr = 0.0;
  for (let i = 0; i < 7; i++) tr += rho.re[i * 7 + i];
  return tr;
}

function isHermitian(rho) {
  for (let i = 0; i < 7; i++) {
    for (let j = 0; j < 7; j++) {
      if (Math.abs(rho.re[i * 7 + j] - rho.re[j * 7 + i]) > 1e-9) return false;
      if (Math.abs(rho.im[i * 7 + j] + rho.im[j * 7 + i]) > 1e-9) return false;
    }
  }
  return true;
}

function purity(rho) {
  let p = 0.0;
  for (let x = 0; x < 49; x++) {
    p += rho.re[x] * rho.re[x] + rho.im[x] * rho.im[x];
  }
  return p;
}

function integration(rho) {
  let num = 0.0;
  let den = 0.0;
  for (let i = 0; i < 7; i++) {
    for (let j = 0; j < 7; j++) {
      const m2 =
        rho.re[i * 7 + j] * rho.re[i * 7 + j] +
        rho.im[i * 7 + j] * rho.im[i * 7 + j];
      if (i === j) den += m2;
      else num += m2;
    }
  }
  return num / (den + EPS);
}

function integrationL1(rho) {
  let total = 0.0;
  for (let i = 0; i < 7; i++) {
    for (let j = 0; j < 7; j++) {
      if (i !== j) {
        total += Math.sqrt(
          rho.re[i * 7 + j] * rho.re[i * 7 + j] +
            rho.im[i * 7 + j] * rho.im[i * 7 + j]
        );
      }
    }
  }
  return total;
}

function cohE(rho, p) {
  const gee = rho.re[E_AXIS * 7 + E_AXIS];
  let off = 0.0;
  for (let j = 0; j < 7; j++) {
    if (j !== E_AXIS) {
      off +=
        rho.re[E_AXIS * 7 + j] * rho.re[E_AXIS * 7 + j] +
        rho.im[E_AXIS * 7 + j] * rho.im[E_AXIS * 7 + j];
    }
  }
  return (gee * gee + 2.0 * off) / (p + EPS);
}

function lineContains(p, q) {
  return q === p || q === (p + 1) % 7 || q === (p + 3) % 7;
}

function copyDensity(rho) {
  return { re: new Float64Array(rho.re), im: new Float64Array(rho.im) };
}

function fanoCycleInplace(rho) {
  for (let i = 0; i < 7; i++) {
    for (let j = 0; j < 7; j++) {
      if (i !== j) {
        rho.re[i * 7 + j] *= FANO_CONTRACTION;
        rho.im[i * 7 + j] *= FANO_CONTRACTION;
      }
    }
  }
}

function fanoExponentialInplace(rho, gamma, dt) {
  for (let i = 0; i < 7; i++) {
    for (let j = 0; j < 7; j++) {
      if (i !== j) {
        let r = 0.0;
        for (let p = 0; p < 7; p++) {
          if (lineContains(p, i) !== lineContains(p, j)) {
            r += gamma / 6.0;
          }
        }
        const mult = Math.exp(-r * dt);
        rho.re[i * 7 + j] *= mult;
        rho.im[i * 7 + j] *= mult;
      }
    }
  }
}

function main() {
  let rngState = 20260710;
  let fails = 0;
  let sumP = 0.0;
  let sumR = 0.0;
  let sumPhi = 0.0;
  let sumPhi1 = 0.0;
  let sumCe = 0.0;
  let sumD = 0.0;
  let sumSig = 0.0;
  const params = new Float64Array(49);
  const sig = new Float64Array(7);
  const lines = [];

  for (let t = 0; t < N_STATES; t++) {
    for (let x = 0; x < 49; x++) {
      rngState = (Math.imul(1103515245, rngState) + 12345) & 0x7fffffff;
      params[x] = (rngState / 2147483648.0) * 2.0 - 1.0;
    }
    const rho = fromCholesky(params);
    const p = purity(rho);
    const r = 1.0 / (7.0 * p);
    const phi = integration(rho);
    const phi1 = integrationL1(rho);
    const ce = cohE(rho, p);
    const d = 1.0 + 6.0 * ce;
    for (let k = 0; k < 7; k++) {
      sig[k] = clampf(1.0 - 7.0 * rho.re[k * 7 + k], 0.0, 1.0);
    }

    if (Math.abs(trace(rho) - 1.0) > 1e-9) fails++;
    if (!isHermitian(rho)) fails++;
    if (p < 1.0 / 7.0 - 1e-9 || p > 1.0 + 1e-9) fails++;
    if (Math.abs(r * 7.0 * p - 1.0) > 1e-9) fails++;
    if (ce < -1e-12 || ce > 1.0 + 1e-9) fails++;
    if (d < 1.0 - 1e-9 || d > 7.0 + 1e-9) fails++;
    if (Math.abs(d - (1.0 + 6.0 * ce)) > 1e-12) fails++;
    for (let k = 0; k < 7; k++) {
      if (sig[k] < -1e-12 || sig[k] > 1.0 + 1e-12) fails++;
    }

    if (t < 500) {
      const cyc = copyDensity(rho);
      fanoCycleInplace(cyc);
      const phiC = integration(cyc);
      if (Math.abs(phiC - phi / 9.0) > 1e-9 * (1.0 + phi)) fails++;
      if (t % 100 === 0) {
        const tau = 1.5 * Math.log(3.0);
        const cont = copyDensity(rho);
        fanoExponentialInplace(cont, 1.0, tau);
        const phiCont = integration(cont);
        if (Math.abs(phiCont - phiC) > 1e-9 * (1.0 + phi)) fails++;
      }
    }

    sumP += p;
    sumR += r;
    sumPhi += phi;
    sumPhi1 += phi1;
    sumCe += ce;
    sumD += d;
    for (let k = 0; k < 7; k++) sumSig += sig[k];

    if (t < 3) {
      lines.push(
        `ORACLE ${t} P=${p} R=${r} PHI=${phi} PHI1=${phi1} COH_E=${ce} D=${d} S0=${sig[0]} S6=${sig[6]}`
      );
    }
  }

  lines.push(
    `CHECKSUM P=${sumP} R=${sumR} PHI=${sumPhi} PHI1=${sumPhi1} COH_E=${sumCe} D=${sumD} SIG=${sumSig}`
  );
  if (fails === 0) {
    lines.push(
      `M1 SELFTEST PASS: ${N_STATES} states, all invariants and exact laws hold`
    );
  } else {
    lines.push(`M1 SELFTEST FAIL: ${fails} failures`);
    process.exitCode = 1;
  }
  process.stdout.write(lines.join("\n") + "\n");
}

main();
