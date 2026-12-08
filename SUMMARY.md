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
* **That flow is derived from the Dirac equation.** For any solution, in any field, the
  antisymmetric part of the Tetrode tensor is the curl of the spin vector $s = \tfrac{\hbar}{2}\psi\gamma_3\tilde\psi$:
  $\sum_\nu \gamma^\nu\wedge T_\nu = I(\nabla\wedge s)$ (`tetrode_skew`). So the symmetric part
  of the Tetrode tensor is Tetrode's plus the divergence of a superpotential built from the spin
  trivector $Is$, antisymmetric as Belinfante's construction requires. That is the Belinfante
  tensor, and its momentum density is Tetrode's plus $\tfrac12\nabla\times s$
  (`belinfante_derived`, `belinfante_slice`). The Tetrode tensor is not symmetric in general: a
  rest wave plus a moving wave has $\nabla\times s \neq 0$ (`tetrode_not_symmetric`).

## 5. Experimental predictions

Every testable consequence derived here is also a prediction of standard Dirac theory and agrees
with experiment:
* $g = 2$, from the Gordon decomposition;
* under P4, the Zeeman shift of one Bohr magneton and BMT spin precession (`zeeman_shift`,
  `bmt_iff_g_eq_two`).

Nothing proved here separates the zitter model from Dirac theory by experiment.

## 6. Summary

* The zitter is a faithful reading of the free plane-wave solutions of the Dirac equation.
* Hestenes' rotor equation P4 is the semiclassical limit of the Dirac equation in a field, with
  $g = 2$, along the flow of the current and in the gauge $eA\cdot v = 0$.
* As a model of a point charge, the model adds P1 and P5, which the Dirac equation does not
  supply. In its classical form, a charge whose orbit carries the spin, it is in tension with
  $g = 2$.

## Open questions

* Proving that the WKB expansion is a valid approximation, rather than assuming its form.
* Checking the matrix correspondence in the Weyl and Majorana representations as well as the
  Dirac representation.
