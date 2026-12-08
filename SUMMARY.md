# The zitter model, machine-checked

*A summary for physicists. No knowledge of Lean is needed to read it.*

This project states Hestenes' zitter model of the electron in the spacetime algebra and checks
its mathematics in the proof assistant Lean 4, with the Mathlib library. A result marked
**proved** has been verified by the computer from the stated assumptions, with no gaps. Every
physical assumption is written down explicitly. Theorem names are given in `code` and listed in
[THEOREMS.md](https://github.com/shreeve/zitter/blob/main/THEOREMS.md). The source is at <https://github.com/shreeve/zitter>.

## Setting

The spacetime algebra is $\mathcal{G}_{1,3}$ with $\gamma_0^2 = 1$, $\gamma_k^2 = -1$,
$I = \gamma_0\gamma_1\gamma_2\gamma_3$, $\sigma_k = \gamma_k\gamma_0$ and $c = 1$. The electron is an even
field $\psi$ obeying the Dirac–Hestenes equation

$$\nabla\psi\, I\sigma_3\, \hbar - eA\psi = m\,\psi\,\gamma_0 .$$

When $\psi\tilde\psi \neq 0$, $\psi = (\rho e^{I\beta})^{1/2} R$ with $R$ a rotor, the comoving frame is
$e_\mu = R\gamma_\mu\tilde R$, and $v = e_0$ is the velocity of the Dirac current. The model adds five
postulates:

| | Postulate |
| --- | --- |
| P1 | The charge moves at the speed of light, with velocity $u = e_0 + e_2$. |
| P2 | In the rest frame of the mean motion, $R(\tau) = e^{-I\sigma_3 \omega\tau/2}$. |
| P3 | $\omega = 2m/\hbar$. |
| P4 | In a field $F$, $\dot R = \frac{e}{2m} F R - \frac{\omega}{2} R\, I\sigma_3$. |
| P5 | The spin $S = \frac{\hbar}{2} R I\sigma_3 \tilde R$ is the orbital angular momentum $m\, r\wedge\dot r$ of the circulating charge. |

## 1. Exact mathematics

These results involve no physical assumption.

* The Dirac–Hestenes equation is equivalent to the matrix Dirac equation, with or without a
  potential (`diracMatrix_iff`, `diracMatrixA_iff`).
* Every spinor with $\psi\tilde\psi \neq 0$ has the canonical form above (`canonical_form`). Spinors
  with $\psi\tilde\psi = 0$ have no such form, but every one of them factors as
  $\psi = \lambda\, V\,\tfrac12(1+\sigma_3)\,\tilde W$ with $V$, $W$ spatial rotors (`singular_factor`).
* The rotors are exactly the even elements with $R\tilde R = 1$, and all of them preserve the
  direction of time (`mem_spinGroup_iff`, `spin_orthochronous`).
* The Fierz identities hold, and the current is future-pointing: timelike when
  $\psi\tilde\psi \neq 0$, lightlike when $\psi\tilde\psi = 0$ (`fierz`, `current_dichotomy`).
* The Gordon decomposition $mJ = J_{\text{conv}} + \nabla\cdot S$ holds (`gordon`).

## 2. What supports the model

* **P2 and P3 follow from the Dirac equation for free plane waves, in every inertial frame.** A
  plane wave $\psi = S e^{-I\sigma_3 p\cdot x/\hbar}$ solves the free equation exactly when $p = m v$,
  and along its worldline the frame turns in the spin plane at $\omega = 2m/\hbar$
  (`movingWave_iff`, `movingWave_frame`).
* Given P1, the charge moves on a helix of radius $\hbar/2m$, and $m\, r\wedge\dot r = S$
  exactly (`moving_zitter_radius`, `moving_spin`).
* The Gordon magnetization is $(e/m)S$: the Dirac current has $g = 2$ (`gordon_charge`).
* **P4 is the semiclassical limit of the Dirac equation, with $g = 2$.** Write
  $\psi = L\, e^{-I\sigma_3 S/\hbar}$ and expand $L = L_0 + \hbar L_1 + \cdots$ (a WKB expansion).
  * The coupled equation is exactly $(\nabla S - eA)L - mL\gamma_0 = -\hbar(\nabla L) I\sigma_3$ (`wkb_iff`).
  * At order $\hbar^0$, $p = \nabla S - eA$ obeys the Hamilton–Jacobi equation $p^2 = m^2$. The
    velocity $v = p/m$ then obeys the Lorentz force $\dot v = \frac{e}{m}F\cdot v$ along its flow, in
    every gauge (`eikonal_lorentz`). The spin direction is left undetermined at this order
    (`eikonal_spin_free`).
  * At order $\hbar$, the equation for $L_1$ has a solution only if the part of
    $\tilde L_0 \nabla L_0$ commuting with $\gamma_0$ vanishes (`solvability`). This condition is
    equivalent to the transport equation $2(v\cdot\nabla)L_0 = -(\nabla v)L_0$ (`transport_core`).
    Since $m\nabla\wedge v = -eF$, along the flow

    $$\dot L_0 = \frac{e}{2m} F L_0 - \tfrac12(\nabla\cdot v) L_0 .$$

  * The last term only rescales $L_0$ (it is the continuity equation). So $R = \psi/\sqrt\rho$ obeys
    **P4 exactly, with $g = 2$ and $\omega = 2m/\hbar$**, in a gauge with $eA\cdot v = 0$ on the
    worldline (`semiclassical_P4`).
  * This is not vacuous. In a null crossed field, an amplitude whose spin turns at rate $\kappa$
    meets the condition exactly when $\kappa = e/2m$, and then every hypothesis holds with
    $F \neq 0$ (`crossedL_solv_iff`, `crossed_semiclassical`).

## 3. What qualifies the model

* **The phase rotation depends on the gauge.** A local gauge change $\psi \mapsto \psi R(\chi(x))$ can
  remove the zitter rotation of a free electron altogether: the electron becomes a constant spinor
  in a pure-gauge potential (`zitter_gauged_away`). What every gauge preserves is the covariant
  frequency $2(p - eA)\cdot v/\hbar = 2m/\hbar$ (`covariant_frequency`).
* **The charge's position on the helix is not observable.** A gauge change moves the charge round
  the helix while leaving the current, spin, axis, radius and frequency unchanged, so no
  gauge-invariant function of $\psi$ can locate it (`no_gaugeInvariant_offset`).
* **P4 holds only in a fixed gauge.** Along a plane wave in a constant potential $A_0$ (so $F = 0$),
  the frame obeys P4 exactly when $eA_0\cdot v = 0$ (`planeWave_P4_iff`).
* **P4 needs a single positive-frequency component.** A free solution with $\rho = 1$ and
  $\beta = 0$, a superposition of positive and negative frequencies, violates P4 for every rate of
  rotation (`mixedWave_not_P4`).
* **The Takabayasi angle is $0$ or $\pi$ only for plane waves.** Two positive-energy plane waves
  superpose to give every $\beta$, $\beta = \pi$ included, with $\psi\tilde\psi \neq 0$ everywhere
  (`twoWave_any`). So $\beta$ does not detect negative energy. Free solutions can also pass through
  $\psi\tilde\psi = 0$ with $\psi \neq 0$, where the canonical form does not exist
  (`mixedSign_singular`).

## 4. What is in tension with the model

* **A circulating point charge gives $g = 1$.** Treated as a classical current loop, P1's charge
  has moment $\frac{e}{2}\, r\wedge\dot r = \frac{e}{2m}S$, half of Dirac's (`loop_moment_half`).
  More generally, no orbit of a charge that carries the spin as $m\, r\wedge\dot r$ gives
  $g = 2$ (`no_orbit_gives_g2`). So P4 and P5 cannot both hold if the charge has the classical
  moment of its orbit.
* **P5 does not come from the canonical (Tetrode) tensor.** For a plane wave that tensor is
  $T_\nu = m\, v_\nu v$, and in the rest frame its momentum density is zero (`tetrode_rest`). The
  spin is instead the orbital angular momentum of the Belinfante flow $\tfrac12\nabla\times s$, since
  $\int x\times(\tfrac12\nabla\times s) = \int s$ (`belinfante_angular_momentum`). That flow is spread
  through the wave and lives where the spin density varies, not on the helix of a point charge.
  Its magnetization current is $(e/m)\nabla\times s$, which gives $g = 2$ (`belinfante_moment`).
  Belinfante's flow is the standard choice of momentum density (the symmetric one), not the only
  one: other improvements of the tensor have the same totals and different local flows.
* **That flow is derived from the Dirac equation.** For any solution, in any field, the
  antisymmetric part of the Tetrode tensor is the curl of the spin vector $s = \tfrac{\hbar}{2}\psi\gamma_3\tilde\psi$:
  $\sum_\nu \gamma^\nu\wedge T_\nu = I(\nabla\wedge s)$ (`tetrode_skew`). So the symmetric part
  of the Tetrode tensor is Tetrode's plus the divergence of a superpotential built from the spin
  trivector $Is$, antisymmetric as Belinfante's construction requires. That is the Belinfante
  tensor, and its momentum density is Tetrode's plus $\tfrac12\nabla\times s$
  (`belinfante_derived`, `belinfante_slice`). The Tetrode tensor is not symmetric in general: a
  rest wave plus a moving wave has $\nabla\times s \neq 0$ (`tetrode_not_symmetric`). The
  construction is Belinfante's (1939, 1940) and Rosenfeld's (1940); its spacetime-algebra form
  for the Dirac field is in Hestenes (1973) and Doran and Lasenby (2003).
* **$g = 2$ means the charge circulates twice as strongly as the momentum.** For Pauli spinors
  the Gordon spin current $(e/m)\nabla\cdot S$ is $2e/m$ times the Belinfante momentum
  $\tfrac12\nabla\times s$ at every point (`gordon_twice_belinfante`). A current that rides with
  the momentum, $(e/m)\cdot\tfrac12\nabla\times s$, has moment $\frac{e}{2m}\int s$: $g = 1$
  (`comoving_charge_g1`). So no model in which the charge and the momentum circulate together
  gives Dirac's moment; a torus or any other orbit is covered by `no_orbit_gives_g2`.
* **A free field cannot hold itself together** (Laue's theorem). A localized, time-periodic,
  source-free Maxwell field is zero everywhere (`maxwell_laue`); the conservation of Maxwell's
  stress tensor is proved from Maxwell's equations (`maxwellT_conserved`). An electron made of
  field needs something else to carry stress.
* **A point charge circling at light speed radiates without bound.** By Liénard's formula (an
  input, not derived), a charge on a circle radiates $\frac23 e^2 v^4/(r^2(1-v^2)^2)$, which
  tends to infinity as $v \to 1$ (`circlePower_tendsto`). On P1's circle, $r = \hbar/2m$, it
  radiates more than $mc^2$ per turn already at $v = 0.9$ (`zitter_radiates_rest_energy`). So P1
  needs an explicit no-radiation postulate.
* **Dirac's aether gauge is not P4's gauge.** In the gauge $eA = c\,v$ of Dirac (1951), P4 at
  $2m/\hbar$ fails along every plane wave (`planeWave_P4_diracGauge`).

## 5. What Hestenes 2025 proposes

*Gyromagnetics of the electron clock* (2025) fills in the model as follows (paraphrased):
* a point charge circling at $c$ on radius $\hbar/2mc$ about a centre of mass (P1), with
  momentum carried along its null velocity and a null "spindle" $m\, r\wedge u$ for the spin (P5);
* the Gordon term read as the circulating charge's flow, with no moment calculated, and a torus
  for the anomalous moment;
* the mass as the energy of the electron's field in a polarizable vacuum;
* Dirac's aether gauge;
* the Takabayasi angle as the chirality of the orbit and the duality ("zilch") angle of the
  ambient field;
* stability against radiation attributed to the zilch field.

Section 4 bears on each: co-moving charge and momentum give $g = 1$; a free field cannot hold
itself together, so the medium must carry stress; a light-speed point charge radiates; the aether
gauge is not P4's. The identification of the Takabayasi angle is not tested here.

## 6. Experimental predictions

Every testable consequence derived here is also a prediction of standard Dirac theory and agrees
with experiment:
* $g = 2$, from the Gordon decomposition;
* under P4, the Zeeman shift of one Bohr magneton and BMT spin precession (`zeeman_shift`,
  `bmt_iff_g_eq_two`).

Nothing proved here separates the zitter model from Dirac theory by experiment.

## 7. Summary

* The zitter is a faithful reading of the free plane-wave solutions of the Dirac equation.
* Hestenes' rotor equation P4 is the semiclassical limit of the Dirac equation in a field, with
  $g = 2$, along the flow of the current and in the gauge $eA\cdot v = 0$.
* As a model of a point charge, the model adds P1 and P5, which the Dirac equation does not
  supply. In its classical form, a charge whose orbit carries the spin, it is in tension with
  $g = 2$, and it needs a no-radiation postulate.
* None of this is new physics: the facts are classical (Laue, Liénard, Gordon, Belinfante). What
  is new is that each is machine-checked and aimed at a named postulate.

## Open questions

* Proving that the WKB expansion is a valid approximation, rather than assuming its form.
* Checking the matrix correspondence in the Weyl and Majorana representations as well as the
  Dirac representation.
* Whether the Takabayasi angle is the duality ("zilch") angle of the field, as Hestenes 2025
  proposes.

## References

M. Laue, *Ann. Phys.* **35**, 524 (1911). A. Liénard, *L'Éclairage Électrique* **16** (1898).
W. Gordon, *Z. Phys.* **50**, 630 (1928). F. J. Belinfante, *Physica* **6**, 887 (1939) and
**7**, 449 (1940). L. Rosenfeld, *Mém. Acad. Roy. Belg., Cl. Sci.* **18**, fasc. 6 (1940).
P. A. M. Dirac, *Nature* **168**, 906 (1951). D. Hestenes, *J. Math. Phys.* **14**, 893 (1973).
C. Doran and A. Lasenby, *Geometric Algebra for Physicists* (Cambridge, 2003). D. Hestenes,
*Gyromagnetics of the electron clock* (2025).
