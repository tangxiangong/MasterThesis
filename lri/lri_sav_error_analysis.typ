// All numerical tables read the verified CSV files in DirichletLRISAV/results/.
// Compile: typst compile lri_sav_error_analysis.typ
#let title-lines = (
  "First-Order Velocity Error Bounds for Two",
  "Low-Regularity Navier–Stokes Integrators",
  "with a Scalar Auxiliary Variable",
)
#let article-keywords = (
  "incompressible Navier–Stokes equations",
  "low-regularity exponential integrators",
  "scalar auxiliary variable method",
  "no-slip boundary conditions",
  "exactly divergence-free finite elements",
)
#set document(
  title: title-lines.join(" "),
  keywords: article-keywords,
)
#set page(
  paper: "a4",
  margin: (left: 23mm, right: 23mm, top: 22mm, bottom: 22mm),
  header: context {
    if counter(page).get().first() > 1 {
      set text(size: 8.3pt, fill: rgb("555555"))
      grid(
        columns: (1fr, auto),
        [Two low-regularity integrators with a scalar auxiliary variable], [No-slip Navier–Stokes flow],
      )
      v(2pt)
      line(length: 100%, stroke: 0.35pt + rgb("aaaaaa"))
    }
  },
  footer: context align(center, text(size: 9pt)[#counter(page).display("1")]),
)
#set text(font: "Libertinus Serif", size: 10.5pt, lang: "en", region: "US")
#set par(justify: true, leading: 0.52em, first-line-indent: 1.5em)
#set heading(numbering: "1.1")
#set math.equation(numbering: "(1)", supplement: [Equation])
// #show math.equation: set text(font: "Latin Modern Math", size: 10.5pt)
#show ref: it => {
  let el = it.element
  if el != none and el.func() == math.equation {
    link(it.target)[(#context counter(math.equation).at(it.target).first())]
  } else {
    it
  }
}
#show heading: set text(font: "Libertinus Serif", weight: "bold", hyphenate: false)
#show heading.where(level: 1): set block(above: 1.3em, below: 0.7em)
#show heading.where(level: 2): set block(above: 0.95em, below: 0.5em)
#show raw: set text(font: "DejaVu Sans Mono", size: 8.2pt)
#let statement(name, body) = block(above: 0.85em, below: 0.7em, breakable: true)[
  #set par(first-line-indent: 0pt)
  *#name.* #body
]
#let proof(body) = block(above: 0.4em, below: 0.7em, breakable: true)[
  #set par(first-line-indent: 0pt)
  *Proof.* #body #h(1fr) $square.filled$
]
#let unnum(body) = math.equation(block: true, numbering: none, body)
#let cite(n) = super([\[#n\]])


#align(center)[
  #text(size: 18pt, weight: "bold", hyphenate: false, title-lines.join(linebreak()))

]
#v(0.9em)
#block(inset: (x: 9pt, y: 8pt), stroke: (left: 1.2pt + rgb("555555")))[
  #set par(first-line-indent: 0pt, leading: 0.45em)
  *Abstract.* We study two low-regularity exponential integrators with a scalar auxiliary variable for the two-dimensional incompressible Navier–Stokes equations with no-slip boundary conditions. The first scheme, LRIa-SAV, applies the Stokes semigroup to the convective force. The second, LRIb-SAV, evaluates convection at the velocity after the Stokes semigroup step. For initial data in the domain of the Stokes operator and conforming, exactly divergence-free finite elements satisfying the stated approximation estimates, both schemes have maximum nodal velocity error $O(tau+h^2)$ in $L^2$ and scalar error $O(tau)$. The constants are independent of the time step $tau$ and mesh size $h$. Both convection stages satisfy the same recurrence. An accumulated quadrature estimate gives their $L^2$ error, and one Stokes step controls their $H^1$ and $L^infinity$ errors. Both schemes have an exact modified-energy balance for every positive step. For both methods, the gradient of $E_h (tau)v_h^(n-1)$ converges at rate $O(tau^(1/2)+h)$. The same rate holds for the gradient of the LRIa node $v_h^n$. For LRIb, a polynomial no-slip initial velocity on the square gives a nodal gradient error that diverges under mesh refinement at a fixed, sufficiently small time step.

  *Keywords:* #article-keywords.join("; ").
]

= Introduction and main result

We analyze two time discretizations of the unforced two-dimensional Navier–Stokes equations with no-slip boundary data. Each couples a Stokes semigroup step to a scalar auxiliary variable (SAV). At a velocity $v$, LRIa uses $E_tau B(v,v)$ and LRIb uses $B(E_tau v,E_tau v)$, where $E_tau$ is the Stokes semigroup over one time step. This difference affects the boundary regularity of the numerical nodes. We show that both placements nevertheless give first-order velocity convergence in the nodal $L^2$ norm, uniformly in the finite element mesh.

The essential change in the analysis is to estimate the accumulated consistency error. Under Dirichlet conditions, a projected convection field need not have zero tangential trace. For both methods the appendix gives smooth initial data for which the first velocity error divided by $tau^2$ is unbounded even in the energy-dual norm. On each spectral component the Stokes semigroup is decreasing. For a constant force, the rectangle rule therefore has a total error of at most one time step times the force norm. The same estimate for a force switched on at an arbitrary time controls the contribution of the force derivative. The equation supplies that variation for $u_0 in D(A)$.

The two nonlinear evaluation stages, $v^n$ for LRIa and $E_tau v^n$ for LRIb, obey the same velocity recursion. We compare both with the unfiltered solution at $t_n$. The extra filter in LRIb contributes an initial error of order $tau$. A single estimate in $L^2$ then suffices. Smoothing over the last step gives the stage bounds used in that estimate, and the explicit velocity formula recovers the LRIb node.

#block(breakable: false)[
  #statement[Theorem A (principal fully discrete conclusion)][
    Consider the two-dimensional unforced Dirichlet problem below with $u_0 in D(A)$. Let the finite element spaces satisfy the conformity and approximation assumptions in @v3-sp-kernel on a shape-regular, quasiuniform mesh, and assume the Dirichlet Stokes estimate @v3-stokes-h2. Initialize either LRI-SAV variant by $v_h^0=P_h u_0$, $S_h^0=1$. Then
    $
      max_(0<=n<=N)norm(v_h^n-u(t_n))<=C(tau+h^2),
      quad max_(0<=n<=N)abs(S_h^n-exp(-t_n/T))<=C tau.
    $ <v3-main-error>
    The constant is independent of $h$, $tau=T/N$, and $N$. There is no time-step/mesh-ratio condition. Each method also satisfies the exact unconditional energy identity proved below.
  ]
]

The spatial velocity estimate @v3-sp-spatial-error supplies the $h^2$ term. The accumulated-defect estimate uses the time variation of the projected force in $L^2$. The spatial argument uses $H^2$ Stokes regularity and an elementwise average of the reconstructed gradient.

The gradient conclusions are stated separately. For LRIa, the nodal gradient error is $O(tau^(1/2)+h)$. For both methods this order holds for the gradient of $E_h (tau)v_h^(n-1)$. For LRIb, a full no-slip finite element node need not have a uniform $H^1$ limit as $h$ tends to zero with $tau$ fixed. The appendix establishes this obstruction by exhibiting smooth initial data for which the first continuous LRIb node has nonzero weak tangential trace.

Related low-regularity constructions and their motivation are described by Li, Ma, and Schratz.#cite(1) Their semi-implicit nonlinear update differs from the two SAV methods studied here. The auxiliary variable follows the general construction of Shen, Xu, and Yang.#cite(2) Ma obtained second-order time convergence for a different energy-stable integrator on a periodic domain under a uniform $H^4$ bound.#cite(3) Here the no-slip boundary makes the position of the Stokes filter decisive for the gradient error, even when the initial velocity is polynomial.

= Dirichlet problem and notation

Let $Omega subset RR^2$ be a bounded convex polygon on which the stationary Dirichlet Stokes problem has $H^2$ regularity. The time-only argument also applies on a smooth bounded domain having that estimate. Fix a final time $T>0$. We consider
$
  partial_t u-Delta u+(u dot nabla)u+nabla p & =0,
                                                  quad nabla dot u=0, && "in" Omega times (0,T], \
                                              u & =0,                 && "on" partial Omega times (0,T], \
                                           u(0) & =u_0.               &&
$ <v3-pde>
All norms and inner products without subscripts are the ordinary, unnormalized $L^2 (Omega)^2$ norm and inner product. Set
$
  H & ={v in L^2 (Omega)^2:nabla dot v=0, quad v dot n=0 "weakly on" partial Omega}, \
  V & =H_0^1 (Omega)^2 inter H, \
  A & =-bb(P)Delta, quad D(A)=H^2 (Omega)^2 inter V,
$ <v3-spaces>
where $bb(P)$ is the orthogonal Leray projection onto $H$. We assume the Stokes estimate
$
  norm(v)_(H^2)<=C norm(A v), quad v in D(A).
$ <v3-stokes-h2>
The positive, self-adjoint operator $A$ has $D(A^(1/2))=V$, and
$
  norm(A^(1/2)v)^2=norm(nabla v)^2, quad E_t=E(t)=exp(-t A).
$ <v3-stokes-half>
Its positive spectral lower bound permits homogeneous graph norms. Constants may depend on $Omega$, $T$, the initial data, and the fixed mesh-family constants.

For $a,b,c in V$, define the trilinear form below. The displayed $H$-valued formula for $B$ applies when $(a dot nabla)b in L^2$, in particular when $a in V inter L^infinity$.
$
  b(a,b,c)=((a dot nabla)b,c), quad
  B(a,b)=bb(P)((a dot nabla)b).
$ <v3-convection>
In general $B(a,b)$ acts on $V$ by $lr(⟨B(a,b),c⟩)=b(a,b,c)$. Integration by parts gives $b(a,b,c)=-b(a,c,b)$ and $b(a,b,b)=0$. On an exactly divergence-free discrete kernel, the skew-symmetrized convection form agrees with $b$. With $F(t)=B(u(t),u(t))$, the projected equation and mild formula are
$
  u_t+A u+F=0, \
  u(t+tau)=E(tau)u(t)-integral_0^tau E(tau-r)F(t+r) dif r.
$ <v3-mild>
The analysis does not identify $A bb(P)f$ with $-bb(P)Delta f$ for an arbitrary smooth field $f$: membership in the generator domain must first be checked. No such identification is needed in the proof.

We take $u_0 in D(A)$ throughout. We estimate the velocity and auxiliary scalar. Estimating the pressure would also require a pressure recovery procedure.


= Both SAV schemes and unconditional stability

== Continuous and finite element realizations

Let $t_n=n tau$, $tau=T/N$, and $s(t)=exp(-t/T)$, so that $s_n=s(t_n)>0$ and $s_n^(-1)<=exp(1)$. The exact SAV is $s(t)$ and its normalized coefficient is one. The exact extended system uses $S'(t)=-S(t)/T+s(t)^(-1)b(u,u,u)$; the last term vanishes by skew symmetry.

For a finite element realization, take $V_h subset V$, and define the orthogonal projector $P_h:L^2 (Omega)^2 arrow V_h$ and the discrete operators by
$
        (A_h v_h,chi_h) & =(nabla v_h, nabla chi_h), \
  (B_h (a_h,b_h),chi_h) & =b(a_h,b_h,chi_h), quad chi_h in V_h, \
                E_h (t) & =exp(-t A_h).
$ <discrete-operators>
All mass matrices and exponentials here are exact at the level of the mathematical scheme. Spatial approximation assumptions are given in the finite element section below.

To state identities once, use $L=A$, $cal(T)_tau=E_tau$, $cal(B)=B$ for the continuous realization, or $L=A_h$, $cal(T)_tau=E_h (tau)$, $cal(B)=B_h$ for the finite element realization. Let $v^n,S^n$ denote the corresponding numerical variables in this section. Define
$
        w_n & =cal(T)_tau v^(n-1), \
  f_("a",n) & =cal(T)_tau cal(B)(v^(n-1),v^(n-1)), \
  f_("b",n) & =cal(B)(w_n,w_n).
$ <both-filters>
For $ell in {"a","b"}$, the scheme is
$
                v^n & =w_n-tau (S^n/s_n)f_(ell,n), \
  (S^n-S^(n-1))/tau & =-S^n/T+s_n^(-1) (f_(ell,n),v^n).
$ <both-schemes>
The force choices in @both-filters define LRIa-SAV and LRIb-SAV, respectively. A standard initialization is $S^0=1$ and, in finite elements, $v_h^0=P_h u_0$.

Both fully discrete updates belong to $V_h subset H_0^1 (Omega)^2$. In continuous space $E_tau:H arrow D(A)$ for $tau>0$. Beginning with $u_0 in D(A)$, the LRIa update stays in $D(A)$ by induction. For LRIb, $w_n in D(A)$ whenever $v^(n-1) in H$. Hence both force formulas are $H$-valued at every step. The continuous LRIb node belongs to $H$ and may have nonzero tangential trace, as shown in the appendix.

== Scalar elimination and unique solvability

#statement[Proposition (one explicit scalar solve)][
  Given the preceding numerical values, define $f=f_(ell,n)$ and $w=w_n$. Then the scheme has the unique solution
  $
    S^n=(S^(n-1)+tau s_n^(-1) (f,w)) /
    (1+tau/T+tau^2s_n^(-2)norm(f)^2), quad
    v^n=w-tau(S^n/s_n)f.
  $ <scalar-elimination>
  The denominator is strictly positive for every $tau>0$.
]
#proof[
  Substitute the velocity update into the scalar equation and collect the terms multiplying $S^n$. The scalar coefficient is precisely the denominator in @scalar-elimination. For LRIb, $(f_("b",n),w_n)=0$, and hence
  $
    S^n=S^(n-1)/(1+tau/T+tau^2s_n^(-2)norm(f_("b",n))^2).
  $ <lrib-positive>
  Therefore $0<S^n<=S^(n-1)$ if $S^0>0$. For LRIa the numerator contains a generally nonzero pairing. Its scalar is real and uniquely determined, but positivity or scalar monotonicity is not needed and is not asserted.
]

== Exact energy identity

Define the joint modified energy and semigroup dissipation by
$
  cal(H)_n=norm(v^n)^2+abs(S^n)^2, quad
  cal(D)_tau (a)=norm(a)^2-norm(cal(T)_tau a)^2.
$ <joint-energy>
By the spectral theorem,
$
  cal(D)_tau (a)=2 integral_0^tau norm(L^(1/2)exp(-r L)a)^2 dif r
  >=2tau norm(L^(1/2)cal(T)_tau a)^2.
$ <spectral-dissipation>

#statement[Theorem (unconditional stability of both SAV methods)][
  For both choices of the convective term and every time step,
  $
    cal(H)_n-cal(H)_(n-1)+cal(D)_tau (v^(n-1))
    +norm(v^n-w_n)^2+abs(S^n-S^(n-1))^2+(2tau/T)abs(S^n)^2=0.
  $ <unconditional-identity>
  Consequently $cal(H)_n<=cal(H)_0$ for every $h$ and $tau>0$, and
  $
    cal(H)_m+sum_(n=1)^m [cal(D)_tau (v^(n-1))+norm(v^n-w_n)^2
      +abs(S^n-S^(n-1))^2]+(2tau/T)sum_(n=1)^m abs(S^n)^2=cal(H)_0.
  $ <unconditional-sum>
]
#proof[
  Pair $v^n-w_n=-tau(S^n/s_n)f_(ell,n)$ with $2v^n$, and multiply the scalar equation by $2tau S^n$. The nonlinear terms cancel exactly. Apply
  $2(a-b,a)=norm(a)^2-norm(b)^2+norm(a-b)^2$
  to the velocity pair and its scalar counterpart, then use
  $norm(w_n)^2=norm(v^(n-1))^2-cal(D)_tau (v^(n-1))$.
  This gives @unconditional-identity. Summation proves @unconditional-sum. The argument does not require $(f_("a",n),w_n)=0$ and does not use a CFL restriction.
]

For a general inf-sup stable pair whose discrete kernel is only weakly divergence-free, use the skew convection form
$
  b_"skew" (a,b,c)=1/2 [((a dot nabla)b,c)-((a dot nabla)c,b)].
$ <skew-discrete-extension>
The solvability and energy identities above remain valid, and LRIb scalar positivity follows from skew symmetry. The convergence proof below is for the exactly divergence-free subspace $V_h subset V$; it does not silently assert the same pressure-free approximation theorem for a general weakly divergence-free pair.


= Spatial approximation and regularity of the Galerkin solution

== Finite element hypotheses

On a shape-regular, quasiuniform mesh of size $h$ let $V_h$ consist of conforming piecewise polynomials of bounded degree. We require only
$
  V_h subset V, quad
  inf_(z_h in V_h) norm(nabla(v-z_h))<=C h norm(v)_(H^2)
  quad (v in D(A)).
$ <v3-sp-kernel>
This formulation covers both mixed and streamfunction constructions. For example, let $X_h subset H_0^1 (Omega)^2$, $Q_h subset L_0^2 (Omega)$, and let $V_h$ be the kernel of the discrete divergence. If $nabla dot X_h subset Q_h$, then testing with the divergence itself gives $V_h subset V$. A divergence-preserving Fortin map with first-order gradient approximation on $D(A)$ supplies the second condition. See Guzmán and Neilan for exactly divergence-free elements on barycentric refinements.#cite(4) The discrete kernels of ordinary continuous-pressure Taylor–Hood and MINI pairs generally have only weak divergence freedom. Section 7 verifies @v3-sp-kernel directly for the streamfunction elements used in the experiments.

Let $P_h:L^2 (Omega)^2 arrow V_h$ be the orthogonal $L^2$ projection. Define the discrete Stokes and convection operators by
$
        (A_h v_h,w_h) & =(nabla v_h, nabla w_h), \
  (B_h (a_h,b_h),w_h) & =((a_h dot nabla)b_h,w_h), quad a_h,b_h,w_h in V_h.
$ <v3-sp-operators>
The divergence correction in the skew convection form vanishes on $V_h$. In particular, $(B_h (a_h,b_h),b_h)=0$. The ordinary $L^2$ inner product is used throughout. All constants below may depend on the domain, final time, and mesh regularity, but are independent of $h$.

== Projection estimates and discrete Sobolev inequalities

Define the Stokes projection $R_h:V arrow V_h$ by
$
  (nabla R_h v, nabla w_h)=(nabla v, nabla w_h), quad w_h in V_h.
$ <v3-sp-ritz>
#statement[Lemma (projection and inverse estimates)][
  Condition @v3-sp-kernel and stationary Stokes regularity imply
  $
    norm(v-R_h v)+h norm(nabla(v-R_h v))<=C h^2 norm(v)_(H^2),
    quad v in D(A),
  $ <v3-sp-ritz-error>
  $
    norm(P_h v)_(H^1)<=C norm(v)_(H^1), quad v in V, \
    A_h R_h v=P_h A v, quad v in D(A).
  $ <v3-sp-projection-stability>
  The mesh inverse inequalities give
  $
    norm(A_h v_h)<=C h^(-2)norm(v_h), quad
    norm(A_h v_h)<=C h^(-1)norm(nabla v_h).
  $ <v3-sp-inverse>
]
#proof[
  Orthogonality and @v3-sp-kernel give the gradient estimate. In fact, for any $v in V$, $e=v-R_h v$ belongs to $H$. Solve $A z=e$ and use Ritz orthogonality again,
  $
    norm(e)^2=(nabla e, nabla(z-R_h z))
    <=C h norm(nabla e)norm(e).
  $
  Thus $norm(e)<=C h norm(nabla e)$ for all $v in V$, proving @v3-sp-ritz-error when $v in D(A)$. Since $P_h v-R_h v=P_h e$, the inverse inequality yields
  $
    norm(nabla(P_h v-R_h v))<=C h^(-1)norm(e)<=C norm(nabla v).
  $
  The energy contraction of $R_h$ proves the first part of @v3-sp-projection-stability. Testing against $V_h$ gives the second. Finally, the variational definition of $A_h$ and the finite element inverse inequality give @v3-sp-inverse.
]

#block(breakable: false)[
  #statement[Lemma (discrete Agmon and gradient estimates)][
    For every $v_h in V_h$,
    $
      norm(v_h)_(L^infinity) & <=C norm(v_h)^(1/2)norm(A_h v_h)^(1/2), \
       norm(nabla v_h)_(L^4) & <=C norm(nabla v_h)^(1/2)norm(A_h v_h)^(1/2).
    $ <v3-sp-discrete-sobolev>
  ]
]

#proof[
  Write $b=norm(A_h v_h)$ and reconstruct $v=A^(-1) A_h v_h$. Then $R_h v=v_h$ and $norm(v)_(H^2)<=C b$. By @v3-sp-ritz-error and @v3-sp-inverse,
  $
    norm(nabla v)<=norm(nabla v_h)+C h b<=C norm(nabla v_h).
  $
  Let $P_0$ average each component on each cell. It is contractive in $L^4$, and the elementwise Poincaré inequality gives $norm(nabla v-P_0 nabla v)<=C h b$. Apply the polynomial inverse inequality to $nabla v_h-P_0 nabla v$ on each cell and sum. This yields
  $
    norm(nabla v_h)_(L^4)
    & <=norm(nabla v)_(L^4)+C h^(-1/2)norm(nabla v_h-P_0 nabla v) \
    & <=C norm(nabla v)^(1/2)b^(1/2)+C h^(1/2)b
    <=C norm(nabla v_h)^(1/2)b^(1/2).
  $
  This proves the gradient estimate. The two-dimensional Gagliardo–Nirenberg inequality for zero-trace functions gives the other estimate directly,
  $
    norm(v_h)_(L^infinity)
    & <=C norm(v_h)^(1/3) norm(nabla v_h)_(L^4)^(2/3) \
    & <=C (norm(v_h) norm(nabla v_h) b)^(1/3)
    <=C norm(v_h)^(1/2)b^(1/2).
  $
  The last inequality follows from
  $norm(nabla v_h)^2=(A_h v_h,v_h)<=b norm(v_h)$.
]

== Uniform bounds for the actual semidiscrete trajectory

Let $U_h$ be the ordinary Galerkin solution, defined by
$
  U'_h+A_h U_h+B_h (U_h,U_h)=0, quad U_h (0)=P_h u_0,
$ <v3-sp-galerkin-ode>
with $u_0 in D(A)$. This trajectory supplies the reference values for temporal error estimates.

#block(breakable: false)[
  #statement[Lemma (uniform graph and time-derivative bounds)][
    The solution of @v3-sp-galerkin-ode exists on $[0,T]$ and satisfies
    $
      sup_(0<=t<=T) (norm(U_h (t))_(H^1)+norm(A_h U_h (t))+norm(U'_h (t)))
      <=C,
    $ <v3-sp-uniform-graph>
    $
      integral_0^T norm(nabla U'_h (t))^2 dif t<=C.
    $ <v3-sp-time-energy>
  ]
]

#proof[
  Testing @v3-sp-galerkin-ode with $U_h$ yields
  $
    1/2 dif/(dif t)norm(U_h)^2+norm(nabla U_h)^2=0.
  $ <v3-sp-continuous-energy>
  This identity gives a uniform $L^infinity (0,T;L^2)$ bound and an integrated $H^1$ bound. It also prevents finite-time blow-up of the finite-dimensional ODE.

  The initial graph norm is controlled by the exact Ritz identity:
  $
    A_h P_h u_0=P_h A u_0+A_h (P_h-R_h)u_0.
  $
  Because $(P_h-R_h)u_0=P_h (u_0-R_h u_0)$, @v3-sp-ritz-error and @v3-sp-inverse give
  $
    norm(A_h P_h u_0)<=C norm(u_0)_(H^2).
  $ <v3-sp-initial-graph>
  The projection stability and discrete Agmon estimate also bound $norm(B_h (P_h u_0,P_h u_0))$. Hence $w_h (0)=U'_h (0)$ is uniformly bounded in $L^2$.

  Differentiate the finite-dimensional equation, put $w_h=U'_h$, and test with $w_h$. Skew symmetry eliminates $b(U_h,w_h,w_h)$. Ladyzhenskaya's inequality gives
  $
    1/2 dif/(dif t)norm(w_h)^2+norm(nabla w_h)^2 & =-b(w_h,U_h,w_h), \
                                abs(b(w_h,U_h,w_h)) & <=C norm(nabla U_h)norm(w_h)norm(nabla w_h) \
                                                    & <=1/2 norm(nabla w_h)^2
                                                      +C norm(nabla U_h)^2 norm(w_h)^2.
  $ <v3-sp-differentiated-energy>
  The coefficient $norm(nabla U_h)^2$ is uniformly integrable by @v3-sp-continuous-energy. Gronwall's inequality therefore proves
  $
    sup_(0<=t<=T)norm(w_h (t))^2
    +integral_0^T norm(nabla w_h (t))^2 dif t<=C.
  $ <v3-sp-w-bound>
  Testing the Galerkin equation with $U_h (t)$ now yields a pointwise $H^1$ estimate:
  $
    norm(nabla U_h (t))^2
    =-(w_h (t),U_h (t))<=norm(w_h (t))norm(U_h (t))<=C.
  $ <v3-sp-pointwise-h1>
  Finally, if $X=norm(A_h U_h (t))$, the equation and discrete Agmon inequality imply
  $
    X<=norm(w_h)+norm(U_h)_(L^infinity)norm(nabla U_h)
    <=C_0+C_1 X^(1/2).
  $ <v3-sp-graph-absorption>
  Young's inequality absorbs half of $X$, proving @v3-sp-uniform-graph and @v3-sp-time-energy. These bounds follow from the initial graph bound and the finite element estimates above; they require neither a uniform $H^2$ norm of $U'_h$ nor a zero-trace condition on the projected convection.
]

== Time variation of the nonlinear force

#block(breakable: false)[
  #statement[Corollary (uniform force variation)][
    For $f_h=B_h (U_h,U_h)$,
    $
      norm(f_h)_(L^infinity (0,T;H))+norm(f'_h)_(L^2 (0,T;H))<=C,
      quad integral_0^T norm(f'_h (t)) dif t<=C.
    $ <v3-sp-force-bv>
  ]
]

#proof[
  The force itself is bounded by $norm(U_h)_(L^infinity)norm(nabla U_h)$. With $w_h=U'_h$, differentiation and $L^2$ contractivity of $P_h$ give
  $
    norm(f'_h) & <=norm(w_h)_(L^4)norm(nabla U_h)_(L^4)
                 +norm(U_h)_(L^infinity)norm(nabla w_h) \
               & <=C norm(nabla w_h).
  $ <v3-sp-force-derivative>
  Indeed, $H_0^1$ embeds into $L^4$, and @v3-sp-discrete-sobolev and @v3-sp-uniform-graph control the two factors involving $U_h$. Now apply @v3-sp-time-energy and Cauchy–Schwarz in time.
]

== Spatial approximation of the velocity

#block(breakable: false)[
  #statement[Lemma (uniform spatial velocity error)][
    For $u_0 in D(A)$, the semidiscrete velocity initialized by $P_h u_0$ satisfies
    $
      sup_(0<=t<=T)norm(u(t)-U_h (t))<=C h^2, quad
      sup_(0<=t<=T)norm(u(t)-U_h (t))_(H^1)<=C h.
    $ <v3-sp-spatial-error>
    The constant is uniform in $h$ and may depend on the initial data, domain, final time, and mesh regularity.
  ]
]


#proof[
  *Linear flow.* Put $tilde(E)_h (t)=E_h (t)P_h$ and $D(t)=tilde(E)_h (t)-E(t)$. We first show
  $
    norm(D(t)z)<=C h^2 norm(A z), quad z in D(A), quad 0<=t<=T.
  $ <v3-sp-linear-flow>
  For $w(s)=E(s)z$, let $r(s)=(R_h-P_h)w(s)$ and $d(s)=tilde(E)_h (s)z-P_h w(s)$. By the Ritz identity,
  $
    d'+A_h d=A_h r, quad d(0)=0, quad
    norm(r(s))+s norm(r'(s))<=C h^2 norm(A z) quad (s>0).
  $
  Indeed, $R_h-P_h=P_h (R_h-I)$ and $norm(A w(s))+s norm(A w'(s))<=C norm(A z)$ by spectral calculus. Split the integral for $d(t)$ at $t/2$ and integrate by parts on the second half,
  $
    d(t) & =integral_0^(t/2) A_h E_h (t-s)r(s) dif s+r(t)-E_h (t/2)r(t/2) \
         & quad -integral_(t/2)^t E_h (t-s)r'(s) dif s.
  $
  The two integrals are bounded by $C h^2 norm(A z)$ since $norm(A_h E_h (t-s))<=C/(t-s)$ and each half contributes a factor $ln 2$. Best approximation bounds $P_h w(t)-w(t)$, proving @v3-sp-linear-flow also at $t=0$.

  The time integral $G(t)=integral_0^t D(s) dif s$ has the same order on all of $H$. Indeed, for $z=A^(-1)g$ the Ritz identity gives
  $
    G(t)g=(I-E_h (t))(R_h-P_h)z+(P_h-I)z-D(t)z.
  $ <v3-sp-integrated-flow>
  Thus $norm(G(t)g)<=C h^2 norm(g)$ by @v3-sp-linear-flow and @v3-sp-ritz-error.

  *Continuous reference.* The bounds @v3-sp-uniform-graph–@v3-sp-force-bv hold for $u$ and $f=B(u,u)$ as well. To see this, project the equation and $u_0$ onto the first $m$ Stokes eigenvectors. The projection commutes with $A$ and contracts its graph norm. The preceding energy estimates apply with the continuous Agmon and gradient inequalities. The resulting uniform $H^2$ bound and Lipschitz continuity in $H$ give compactness in $C([0,T];H^s)$ for $1<s<2$ by interpolation and compact embedding. In particular, the convective products converge in $C([0,T];L^2)$ along a subsequence. Testing against each eigenvector gives the equation in the limit. The difference estimate used in @v3-sp-differentiated-energy gives uniqueness. Weak compactness passes the derivative bounds to the limit, including $f' in L^2 (0,T;H)$. Finally,
  $
    u_t (t)=E(t)(-A u_0-f(0))-integral_0^t E(t-r)f'(r) dif r
  $
  follows by differentiating the mild formula after a change of variables. This gives a continuous representative in $H$ for $u_t$ and hence for $A u=-u_t-f$ up to $t=0$.

  *Comparison of the mild solutions.* The initial term is bounded by @v3-sp-linear-flow. For the common force, integration by parts gives
  $
    integral_0^t D(t-r) f(r) dif r=G(t)f(0)+integral_0^t G(t-r)f'(r) dif r.
  $
  Both terms are $O(h^2)$ by @v3-sp-integrated-flow and the force variation bound.

  It remains to control the difference in the convection forces in the two mild solutions. Put $e=U_h-u$. Pairing $B_h (U_h,U_h)-P_h f$ with $chi_h in V_h$ and integrating by parts gives
  $-b(e,chi_h,U_h)-b(u,chi_h,e)$. Its absolute value is at most
  $(norm(U_h)_(L^infinity)+norm(u)_(L^infinity))norm(e)norm(nabla chi_h)$.
  The graph and Agmon bounds thus control the discrete energy-dual norm of the force difference by $C norm(e)$. The spectral bound $norm(A_h^(1/2)E_h (r))<=C r^(-1/2)$ in the mild equation now yields
  $
    norm(e(t))<=C h^2+C integral_0^t (t-r)^(-1/2)norm(e(r)) dif r.
  $
  Iterating this inequality once convolves the kernel with itself, giving the constant $pi$. Ordinary Gronwall then gives $sup_t norm(e(t))<=C h^2$. Finally, $U_h-R_h u$ has $L^2$ norm of order $h^2$. The mesh inverse inequality controls its $H^1$ norm by $C h$, and @v3-sp-ritz-error controls $R_h u-u$ by the same order.
]

For related estimates on spatial Navier–Stokes approximation and initial-time regularity, see Heywood and Rannacher.#cite(5)

For any nodal approximation $v_h^n$, the spatial and temporal errors separate as
$
  max_n norm(v_h^n-u(t_n))
  <=max_n norm(v_h^n-U_h (t_n))+C h^2.
$ <v3-sp-error-transfer>
The corresponding spatial contribution to an accumulated gradient estimate satisfies
$
  (tau sum_(n=1)^N norm(nabla(U_h (t_n)-u(t_n)))^2)^(1/2)<=C h.
$ <v3-sp-gradient-transfer>
Thus the base spatial orders remain $h^2$ and $h$. Using the actual semidiscrete trajectory avoids a residual involving $R_h partial_t u$ and supplies the mesh-independent graph and force-variation estimates needed for the temporal analysis.


= Temporal convergence without a mesh restriction

== A common stage for both schemes

Use $L=A$, $cal(B)=B$, $U=u$ in continuous space and $L=A_h$, $cal(B)=B_h$, $U=U_h$ on the discrete kernel. Write $E_t=exp(-t L)$, $E=E_tau$, $F(a)=cal(B)(a,a)$, $U_n=U(t_n)$ and $f(t)=F(U(t))$. Set $f_k=f(t_k)$. The previous section gives
$
  sup_(0<=t<=T) (norm(L U(t))+norm(U'(t))+norm(f(t)))
  +integral_0^T norm(f'(t)) dif t<=C.
$ <v3-t-reference-bounds>
In particular, $norm(U_n-U_(n-1))+norm((I-E)U_n)<=C tau$. Define the stage at which the next convection is evaluated by
$
  Y_n=cases(
    v^n & "for LRIa",
    E v^n & "for LRIb".
  )
  quad x_n=Y_n-U_n, quad eta_n=S^n-s_n.
$ <v3-t-stage-definitions>
At index $n$ both stages are compared with the unfiltered $U_n$. Applying $E$ to the LRIb update and using the LRIa update directly gives
$
  Y_n=E Y_(n-1)-tau (S^n/s_n) E F(Y_(n-1)).
$ <v3-t-common-stage>
Thus, for $v^0=U_0$, $S^0=1$, the initial error $x_0$ is zero for LRIa and $(E-I)U_0$ for LRIb. In both cases $norm(x_0)<=C tau$ and $eta_0=0$. The two scalars still obey their respective equations in @both-schemes.

For later use write
$
  M(a)=norm(a)_(L^infinity)+norm(a)_(H^1), quad norm(g)_(-1)=norm(L^(-1/2)g).
$
Agmon's inequality, the energy identity for $L^(1/2)$ and the spectral bound $norm(L E_t)<=C/t$ give, for $0<t<=T$,
$
  M(E_t a)<=C t^(-1/2)norm(a), quad
  norm(E_t g)<=C t^(-1/2)norm(g)_(-1).
$ <v3-t-smoothing>
Here and below operator bounds on the discrete space are uniform in $h$. In particular, $M(U(t))$ and $M(Y_0)$ are bounded by the graph estimates.

== A rectangle rule for the accumulated force

#statement[Lemma (accumulated quadrature error)][
  The common stage recursion has the following consistency estimate,
  $
    chi_n=U_n-E^n U_0+tau sum_(k=1)^n E^(n-k+1) f(t_(k-1)),
    quad max_n norm(chi_n)<=C tau.
  $ <v3-t-a-accumulated-bound>
]
#proof[
  By the mild formula $chi_n$ is the left rectangle sum minus the integral of $E_(t_n-r) f(r)$.
  For a constant force over $m$ steps, the error operator is
  $
    K_m=tau sum_(j=1)^m E^j-integral_0^(m tau) E_s dif s.
  $
  At every spectral value $lambda$, the integral of $exp(-s lambda)$ lies between the right and left rectangle sums. Subtracting those sums gives
  $
    0<=-K_m (lambda)<=tau(1-exp(-m tau lambda))<=tau.
  $ <v3-t-rectangle>
  Now switch on a constant force at $s in (t_(j-1),t_j]$. Its error operator is
  $
    D_n (s)=K_(n-j)-integral_s^(t_j) E_(t_n-r) dif r, quad K_0=0.
  $
  For $a=exp(-(t_n-t_j) lambda)$, @v3-t-rectangle gives
  $0<=-D_n (s)(lambda)<=tau(1-a)+(t_j-s)a<=tau$.
  Writing $f(r)=f_0+integral_0^r f'(s) dif s$ and interchanging integration and summation therefore yields
  $
    chi_n &=K_n f_0+integral_0^(t_n) D_n (s) f'(s) dif s, \
    norm(chi_n)&<=tau lr((norm(f_0)+integral_0^(t_n) norm(f'(s)) dif s)).
  $ <v3-t-abel>
  The right side is $O(tau)$ by @v3-t-reference-bounds.
]

== Joint velocity and scalar estimate

#statement[Theorem (first-order temporal convergence)][
  For either scheme with $v^0=U_0$ and $S^0=1$,
  $
    max_(0<=n<=N) (norm(v^n-U_n)+norm(x_n)+abs(eta_n))<=C tau.
  $ <v3-t-main-theorem>
  For $0<tau<=tau_0$ we also have $max_n M(x_n)<=C tau^(1/2)$. Both $C$ and $tau_0>0$ are independent of the spatial mesh.
]
#proof[
  *Bounds up to a possible first exit.* Fix $K$ larger by at least one than the uniform bounds for $M(Y_0)$ and $sup_t M(U(t))$. Suppose $M(Y_i)<=K$ for $0<=i<n$. All estimates below hold through step $n$, including when it is the first index to violate this bound. By @unconditional-identity, $abs(S^k/s_k)<=C$ for all $k$. For $i<n$ we have
  $
    norm(F(Y_i))<=C_K, quad
    norm(F(Y_i)-f_i)_(-1)<=C_K norm(x_i).
  $ <v3-t-refined-lipschitz>
  Indeed, pairing the difference with an energy-space test function $phi$ and using incompressibility gives
  $
    (F(Y_i)-f_i,phi)=-b(x_i,phi,Y_i)-b(U_i,phi,x_i).
  $
  Its absolute value is bounded by $(M(Y_i)+M(U_i))norm(x_i)norm(nabla phi)$.

  *Scalar error.* Write $i=k-1$, $Y=Y_i$ and let $f_(ell,k)$ be the actual nodal force in @both-filters. Substitution of the velocity formula gives
  $
    (f_(ell,k),v^k)=(f_(ell,k),w_k)-tau(S^k/s_k)norm(f_(ell,k))^2.
  $
  The last term is $O_K (tau)$ by @v3-t-refined-lipschitz. For LRIb the first term vanishes. For LRIa it equals
  $
    (E F(Y),E Y)=(F(Y),(E^2-I)Y),
  $
  by self-adjointness and skew symmetry. Since $norm((E^2-I)Y)<=2 norm(x_i)+2tau norm(L U_i)$, either pairing with $v^k$ is bounded by $C_K (norm(x_i)+tau)$. The exact scalar satisfies $abs((1+tau/T)s_k-s_i)<=C tau^2$. Subtracting this relation from the scalar step gives
  $
    abs((1+tau/T)eta_k-eta_(k-1))<=C_K tau(norm(x_(k-1))+tau), \
    abs(eta_k)<=C_K tau+C_K tau sum_(i=0)^(k-1) norm(x_i), quad 1<=k<=n.
  $ <v3-t-scalar-recurrence>

  *Velocity error.* Iteration of @v3-t-common-stage gives
  $
    x_n & =E^n x_0-chi_n \
        & quad -tau sum_(k=1)^n E^(n-k+1)
          lr([F(Y_(k-1))-f_(k-1)+(eta_k/s_k) F(Y_(k-1))]).
  $ <v3-t-mild-stage-error>
  Use @v3-t-smoothing on the force difference and contractivity on the term containing $eta_k$. The lemma and @v3-t-refined-lipschitz give
  $
    norm(x_n)<=C_K tau+C_K tau sum_(i=0)^(n-1)
      ((n-i)tau)^(-1/2) norm(x_i)+C_K tau sum_(k=1)^n abs(eta_k).
  $
  Substitute @v3-t-scalar-recurrence and use $n tau<=T$. With $a_i=norm(x_i)$ and $q_j=(j tau)^(-1/2)$ this reads
  $
    a_n<=C_K tau+C_K tau sum_(i=0)^(n-1) q_(n-i) a_i.
  $ <v3-t-refined-velocity>
  The same bound holds at each earlier index. Since $tau sum_(j=1)^n q_j<=2 sqrt(T)$ and
  $
    tau sum_(j=1)^(m-1) q_j q_(m-j)
    =sum_(j=1)^(m-1) 1/sqrt(j(m-j))<=4,
  $
  substituting the inequality once into itself gives $a_n<=C_K tau+C_K tau sum_(i=0)^(n-1) a_i$. The last kernel bound follows by splitting at $m/2$ and summing $j^(-1/2)$ on the first half. Ordinary discrete Gronwall and @v3-t-scalar-recurrence now give
  $
    max_(0<=k<=n) (norm(x_k)+abs(eta_k))<=C_K tau.
  $ <v3-t-refined-stage>

  *Closing the stage bound.* Subtract $U_n$ directly in @v3-t-common-stage,
  $
    x_n=E x_(n-1)-tau(S^n/s_n) E F(Y_(n-1))+E U_(n-1)-U_n.
  $ <v3-t-last-step>
  Every term is in $D(L)$. Since $norm(L E)<=C/tau$ and $L E U_(n-1)=E L U_(n-1)$,
  $
    norm(L x_n)<=C tau^(-1)norm(x_(n-1))+C_K
      +norm(L U_(n-1))+norm(L U_n)<=C_K.
  $ <v3-t-stage-graph>
  At zero, $norm(L x_0)<=2 norm(L U_0)$. Thus Agmon's inequality and
  $norm(L^(1/2)x)^2=(L x,x)$ give
  $
    M(x_k)<=C sqrt(norm(x_k)norm(L x_k))<=C_K sqrt(tau), quad 0<=k<=n.
  $ <v3-t-stage-bound>
  Choose $tau_0$ so that $C_K sqrt(tau_0)<1$. Then $M(Y_n)<K$, ruling out a first exit. This also proves a uniform bound for $norm(L Y_n)$ on the full grid.

  #block(breakable: false)[
    *Recovery of the nodes.* For LRIa, $v^n=Y_n$. For LRIb,
    $
      v^n-U_n=x_(n-1)+(U_(n-1)-U_n)-tau(S^n/s_n) F(Y_(n-1)).
    $ <v3-t-raw-recovery>
  ]
  Here $U_(n-1)-U_n=(I-E)U_(n-1)+integral_0^tau E_(tau-r) f(t_(n-1)+r) dif r$. Both contributions are $O(tau)$ in $H$ by @v3-t-reference-bounds. This proves the nodal estimate without differentiating a raw LRIb node. For $tau>=tau_0$, the numerical energy, contractivity of $E$ and the reference bounds control the left side of @v3-t-main-theorem by a constant, which is at most $C tau/tau_0$ after enlarging $C$.
]

For $0<beta<1$ and $tau<=tau_0$, spectral interpolation gives the fractional estimate directly,
$
  norm(L^beta x_n)<=norm(x_n)^(1-beta) norm(L x_n)^beta<=C_beta tau^(1-beta).
$

= Fully discrete and time-only error estimates

== Completion of the fully discrete theorem

#statement[Theorem (velocity and SAV errors without a mesh condition)][
  Under the finite element hypotheses of Theorem A, with $u_0 in D(A)$, both schemes satisfy
  $
    max_(0<=n<=N)norm(v_h^n-u(t_n))<=C(tau+h^2),
    quad max_(0<=n<=N)abs(S_h^n-s_n)<=C tau.
  $ <v3-final-nodal>
  Moreover,
  $
    max_(0<=n<=N)abs(S_h^n/s_n-1)<=C tau.
  $ <v3-final-coefficient>
  These bounds hold for $tau=T/N$ without coupling $tau$ to $h$. Their constants may depend on the stated data, but not on $h$, $tau$, or $N$.
]
#proof[
  Combine @v3-t-main-theorem for $U=U_h$ with @v3-sp-error-transfer. The exact scalar is the same on every mesh. Multiplication by $s_n^(-1)<=exp(1)$ gives @v3-final-coefficient.
]

== Valid gradient and dissipation conclusions

Write $e_h^n=v_h^n-U_h (t_n)$ and $w_(h,n)=E_h (tau)v_h^(n-1)$. Gradient statements refer to the ordinary conforming gradient.

#statement[Proposition (gradient bounds for LRIa nodes and the Stokes semigroup stages of both schemes)][
  Let $0<tau<=tau_0$, where the threshold in the temporal proof is independent of $h$. For LRIa,
  $
    max_(1<=n<=N)norm(nabla(v_h^n-u(t_n)))<=C(tau^(1/2)+h).
  $ <v3-grad-a>
  For both LRIa and LRIb,
  $
    max_(1<=n<=N)norm(nabla(w_(h,n)-u(t_n)))<=C(tau^(1/2)+h).
  $ <v3-grad-stage>
  In each case the corresponding $l^2$-in-time gradient bound follows with the same rate. These are proved upper bounds; no assertion of optimality of the temporal exponent is made.
]
#proof[
  For LRIa, $w_(h,n)=E_h (tau)Y_(n-1)$, while for LRIb, $w_(h,n)=Y_(n-1)$.
  In either case the uniform graph bound on $Y_(n-1)$ and @v3-t-reference-bounds give
  $norm(A_h (w_(h,n)-U_n))<=C$. Moreover
  $
    norm(w_(h,n)-U_n)
    <=norm(x_(n-1))+norm((I-E_h (tau))U_(n-1))+norm(U_n-U_(n-1))<=C tau.
  $
  Interpolating gives $norm(A_h^beta (w_(h,n)-U_n))<=C tau^(1-beta)$ for $0<=beta<=1$. Take $beta=1/2$ and add @v3-sp-spatial-error to obtain @v3-grad-stage.

  For LRIa, $x_n=e_h^n$, so @v3-t-stage-bound and @v3-sp-spatial-error give @v3-grad-a directly. Summation with weight $tau$ gives the accumulated bounds.
]

The threshold in this proposition is independent of the spatial mesh; it introduces no step-to-mesh condition. For LRIb, @v3-grad-stage applies to $w_(h,n)$. The appendix treats $v_h^n$.

We can also bound the accumulated dissipation of the temporal error. Put
$
  D_n=norm(e_h^(n-1))^2-norm(E_h (tau)e_h^(n-1))^2,
  quad d_n=e_h^n-E_h (tau)e_h^(n-1),
  quad eta_n=S_h^n-s_n.
$ <v3-error-diss-def>
For small steps independent of $h$,
$
  max_n (norm(e_h^n)^2+abs(eta_n)^2) & <=C tau^2, \
       sum_(n=1)^N (D_n+norm(d_n)^2) & <=C tau, \
  sum_(n=1)^N abs(eta_n-eta_(n-1))^2 & <=C tau^3,
                                       quad tau sum_(n=1)^N abs(eta_n)^2<=C tau^2.
$ <v3-safe-error-diss>
Indeed, $0<=D_n<=norm(e_h^(n-1))^2$ and
$norm(d_n)^2<=2norm(e_h^n)^2+2norm(e_h^(n-1))^2$.
Summing the nodal $O(tau^2)$ bounds over $N=T/tau$ steps proves the second line. By @v3-t-scalar-recurrence and @v3-t-main-theorem, $abs(eta_n-eta_(n-1))<=C tau^2+(tau/T)abs(eta_n)<=C tau^2$. This proves the third line. These estimates keep the distinction between first-order nodal convergence and a stronger energy-norm assertion that the present boundary setting does not justify.

== Time discretization with continuous space

#statement[Corollary (continuous-space Dirichlet velocity estimate)][
  On either type of bounded domain in Section 2 satisfying @v3-stokes-h2, let $u_0 in D(A)$ and initialize the continuous-space schemes by $v^0=u_0$, $S^0=1$. Then, for each of the two schemes,
  $
    max_(0<=n<=N) (norm(v^n-u(t_n))+abs(S^n-s_n))<=C tau.
  $ <v3-continuum-error>
  No nonlinear zero-trace compatibility or $H^3$ Stokes estimate is required. LRIa nodes are in $V$; LRIb is interpreted as an $H$-valued time update with $V$-valued stages $E_tau v^n$.
]
#proof[
  The continuous bounds in the proof of @v3-sp-spatial-error follow from the spectral Galerkin argument alone. They give @v3-t-reference-bounds with $U=u$. The continuous Agmon inequality gives @v3-t-smoothing, so @v3-t-main-theorem applies with $L=A$ and $cal(B)=B$.
]

The corollary estimates the approximation to the no-slip PDE in $L^2$. It does not turn the unmodified LRIb endpoint formula into a full zero-trace continuous-space method. The appendix gives a precise reason why that stronger assertion would be false.


= Numerical verification with conforming Dirichlet finite elements

== An exactly divergence-free velocity space

We test both methods on $Omega=(0,1)^2$ with homogeneous no-slip velocity boundary conditions. All mass matrices, nonlinear pairings, energies, and errors use the ordinary, unnormalized inner product
$
  (v,w)=integral_Omega v dot w dif x dif y.
$ <num-inner-product>
No periodic boundary condition or manufactured forcing is introduced.

Let $cal(S)_h$ be the one-dimensional space of continuously differentiable, piecewise-cubic Hermite functions whose values and first derivatives vanish at both endpoints. On a uniform $m times m$ rectangular mesh, with nominal mesh size $h=1/m$, define
$
  Psi_h=cal(S)_h ⊗ cal(S)_h, quad
  V_h={ (partial_y psi_h,-partial_x psi_h): psi_h in Psi_h }.
$ <num-fe-space>
The streamfunction space is the fitted tensor-product Bogner–Fox–Schmit construction.#cite(6) Since $Psi_h subset H_0^2 (Omega)$, the velocity space satisfies
$
  V_h subset H_0^1 (Omega)^2, quad nabla dot v_h=0
  quad (v_h in V_h).
$ <num-conformity>
Both velocity components vanish on every boundary edge. The dimension is $4(m-1)^2$. The local components lie in $Q_(3,2)$ and $Q_(2,3)$, respectively.

*Approximation on the square.* For $v in D(A)$ set $psi(x,y)=integral_0^y v_1 (x,r) dif r$. Incompressibility and the zero trace give $nabla psi=(-v_2,v_1)$. Thus $psi$ is constant on the connected boundary, with zero value and zero normal derivative there, and $norm(psi)_(H^3)<=C norm(v)_(H^2)$.

To construct a clamped bicubic approximant $I_h psi$, use the value and first derivatives at every vertex. For the mixed derivative choose one incident edge per vertex, taking a boundary edge at boundary vertices. Since $partial_(x y) psi in H^1 (Omega)$, its trace on the chosen edge belongs to $H^(1/2)$ and has a well-defined average. On a boundary edge this trace is, up to sign, the tangential derivative of the zero normal derivative of $psi$. Thus the boundary data vanish. On each shared edge the endpoint values and tangential derivatives determine the cubic trace. The normal derivatives and mixed data determine its cubic normal derivative trace, so the assembled function lies in $Psi_h$.

After scaling the cell and its neighboring patch to unit size, these functionals are bounded on $H^3$ by Sobolev embedding and the trace inequality. For the local comparison apply exactly the same functionals to arbitrary $H^3$ data, without imposing zero values at boundary vertices. This local operator reproduces every quadratic polynomial since its mixed derivative is constant. On the clamped input its boundary data already vanish. Subtract a quadratic by the Bramble–Hilbert lemma on the rectangular patch $omega_K$ of the cell and its immediate neighbors. Scaling back gives
$
  abs(psi-I_h psi)_(H^j (K))<=C h^(3-j) abs(psi)_(H^3 (omega_K)), quad j=1,2.
$
There are finitely many reference patch shapes and each cell belongs to at most nine patches. Squaring, summing and taking rotated gradients proves @v3-sp-kernel. For $H^4$ streamfunctions the ordinary Hermite interpolant uses pointwise mixed derivatives and reproduces cubics, giving $h^3$ velocity approximation in $L^2$ and $h^2$ in $H^1$. Theorem A only needs the $H^3$ argument.

To assemble the velocity mass and stiffness matrices, let $M_0,M_1,M_2$ be the one-dimensional Gram matrices of the Hermite basis and its first and second derivatives. Tensor assembly gives
$
  M & =M_1 ⊗ M_0+M_0 ⊗ M_1, \
  K & =M_2 ⊗ M_0+2M_1 ⊗ M_1+M_0 ⊗ M_2.
$ <num-matrices>
Six-point Gauss–Legendre quadrature in each coordinate on each element integrates the assembled polynomial forms exactly. A generalized eigendecomposition of $(K,M)$ provides mass-orthonormal coordinates $y$, in which the discrete Stokes operator is the diagonal matrix $Lambda$. All eigenvectors are retained. Thus the eigendecomposition only evaluates the full finite element matrix exponential; it does not reduce the spatial approximation space. If $cal(N)_h (y)$ denotes the assembled projected convection in these coordinates, the semidiscrete reference problem is
$
  y'(t)=-Lambda y(t)-cal(N)_h (y(t)).
$ <num-reference-ode>

== Initial data, implementation, and reference solutions

The initial velocity is the $L^2$ projection of $u_0=(partial_y psi_0,-partial_x psi_0)$, with
$
  psi_0 (x,y)=64 x^2 (1-x)^2 (1+x/2)y^2 (1-y)^2.
$ <num-initial-data>
We initialize $S_h^0=1$. The time refinement studies use $T=0.2$. The spatial refinement studies compare $T=0.01$ and $T=0.2$. The scalar decay time equals the final time of each run, so the exact auxiliary variable is $s_n=exp(-t_n/T)$. The initial projected nonlinear term on the $m=4$ mesh has an $L^2$ norm of approximately $0.27984$.

In mass-orthonormal coordinates, write $w=exp(-tau Lambda)y^(n-1)$ and $q_n=s_n^(-1)$. The two force vectors used by the implementation are
$
  f_(a,n)=exp(-tau Lambda)cal(N)_h (y^(n-1)), quad
  f_(b,n)=cal(N)_h (w).
$ <num-force-vectors>
For either choice $f_n$, the actual update is
$
  S_h^n & =(S_h^(n-1)+tau q_n (f_n,w)) /
          (1+tau/T+tau^2 q_n^2 norm(f_n)^2), \
    y^n & =w-tau q_n S_h^n f_n.
$ <num-scalar-elimination>
The implementation retains the numerator pairing for LRIa and uses its exact cancellation @lrib-positive for LRIb. This prevents roundoff in the pairing from perturbing a small auxiliary scalar. The first-step residual check evaluates both original equations with the assembled force. The Euclidean norm of $y$ is exactly the finite element velocity $L^2$ norm in these coordinates.

We integrate @num-reference-ode with a fourth-order integrating-factor Runge–Kutta method. The temporal comparison uses the same spatial mesh as the SAV run. The spatial comparison uses a finer mesh and samples the reference at the final time. In each case we halve the reference time step until consecutive reference solutions agree within $2 times 10^(-10)$ in the maximum sampled $L^2$ norm and differ by less than $10^(-8)$ in the maximum sampled gradient norm.

== Temporal refinement for both SAV schemes

Fix $m=4$, giving 36 velocity degrees of freedom, and take $N=16,32,dots,2048$ equal time steps. Let $u_h^"ref"$ denote the high-accuracy same-mesh reference velocity. Define
$
  E_0 (N) & =max_(0<=n<=N)norm(v_h^n-u_h^"ref" (t_n)), \
  E_1 (N) & =max_(0<=n<=N)norm(nabla(v_h^n-u_h^"ref" (t_n))), \
  E_S (N) & =max_(0<=n<=N)abs(S_h^n-s_n).
$ <num-temporal-errors>
Each reported rate is $log_2 (E(N)/E(2N))$. The scalar reference is evaluated analytically. For the velocity reference, increasing the number of reference steps from 2048 to 4096 changes the solution by less than $9.24 times 10^(-13)$ at the 2049 sampled times, which include all time nodes used in these tests.

#let results(name) = csv("DirichletLRISAV/results/" + name + ".csv", row-type: dictionary)
#let temporal = results("temporal")
#let spatial = results("spatial")
#let fixed(x, digits) = {
  let parts = str(calc.round(x, digits: digits)).split(".")
  let fraction = parts.at(1, default: "") + "0" * digits
  parts.first() + "." + fraction.slice(0, digits)
}
#let error-rate(error, rate) = {
  let x = float(error)
  let e = int(calc.floor(calc.log(x)))
  let y = calc.round(x / calc.pow(10., e), digits: 5)
  if y >= 10 { e += 1; y /= 10 }
  ($#fixed(y, 5) times 10^(#e)$, if rate == "" [—] else { fixed(float(rate), 4) })
}
#let study-table(headers, rows, caption, columns, size: 9pt, first: right, x: 3pt, y: 5pt) = figure({
  set text(size: size)
  show math.equation: set text(size: size)
  table(
    columns: columns, align: (i, j) => if i == 0 { first } else { right },
    inset: (x: x, y: y), stroke: none,
    table.hline(stroke: 0.8pt),
    table.header(..headers),
    table.hline(stroke: 0.45pt),
    ..rows.flatten(),
    table.hline(stroke: 0.8pt),
  )
}, caption: caption, kind: table)
#let time-rows(variant, m) = {
  temporal.filter(r => r.variant == variant and int(r.cells) == m).sorted(key: r => int(r.steps))
}
#let time-table(variant) = study-table(
  ([$N$], [$E_0 (N)$], [Rate], [$E_1 (N)$], [Rate], [$E_S (N)$], [Rate]),
  time-rows(variant, 4).map(r => (
    r.steps, ..error-rate(r.velocity_error, r.velocity_order),
    ..error-rate(r.gradient_error, r.gradient_order), ..error-rate(r.scalar_error, r.scalar_order),
  )),
  [Maximum nodal temporal errors for #(variant)-SAV on the $m=4$ mesh.],
  (0.45fr, 1.5fr, 0.65fr, 1.5fr, 0.65fr, 1.5fr, 0.65fr),
)
#time-table("LRIa") <num-temporal-lria>

#time-table("LRIb") <num-temporal-lrib>

On the final refinement, the observed $L^2$ velocity rates are $0.9891$ for LRIa and $1.0105$ for LRIb. The corresponding gradient rates are $0.9865$ and $1.0132$. The spatial mesh is fixed in this comparison. For LRIa, the full nodal error increases from 16 to 32 steps. The finer grid samples an earlier peak. On the $m=4$ mesh, the peak moves from $t=0.0125$ to $t=0.00625$. Restricting the 32-step trajectory to the 16-step nodes gives a maximum velocity error of $1.06357 times 10^(-4)$, below the 16-step maximum of $1.67075 times 10^(-4)$.

== Spatial refinement and separation of the time error

At each final time the spatial comparison solution is the high-accuracy semidiscrete finite element velocity on $m=32$ cells per coordinate, with 3844 velocity degrees of freedom. At the final time, define
$
  D_0 (m) & =norm(v_h^N-u_(1/32)^"ref" (T)), \
  D_1 (m) & =norm(nabla(v_h^N-u_(1/32)^"ref" (T))).
$ <num-spatial-errors>
We use $m=2,4,8,16$ and $N=32m^2$, so
$
  tau=(T/32)h^2.
$ <num-space-time-path>
The number of time steps is therefore $128,512,2048,8192$, respectively.
We evaluate both velocities and their gradients at the quadrature points of the $m=32$ mesh. Every comparison cell lies in a single cell of each coarser mesh, so the same tensor quadrature integrates the squared differences exactly.

To separate time and space, let $G_j (m)$ denote the difference in @num-spatial-errors with $v_h^N$ replaced by the computed semidiscrete reference on the trial mesh. Write $epsilon_j (m)$ for the difference between these two trial-mesh velocities in the corresponding norm. The reverse triangle inequality gives
$
  abs(D_j (m)-G_j (m))<=epsilon_j (m), quad j=0,1.
$
The reference refinements check time resolution on each mesh. The reported rates compare against a fixed finer space, so the spatial error of that reference also affects them.

#let spatial-table(t) = {
  let rows(variant) = spatial.filter(r => r.variant == variant and float(r.final_time) == t)
    .sorted(key: r => int(r.cells)).map(r => (
      r.variant, r.cells, ..error-rate(r.velocity_error, r.velocity_order),
      ..error-rate(r.gradient_error, r.gradient_order),
    ))
  study-table(
    ([Scheme], [$m$], [$D_0 (m)$], [Rate], [$D_1 (m)$], [Rate]),
    rows("LRIa") + (table.hline(stroke: 0.35pt),) + rows("LRIb"),
    [Spatial reference differences at $T=#t$. The comparison mesh has $m=32$, and each tested mesh uses $N=32m^2$.],
    (0.8fr, 0.45fr, 1.6fr, 0.7fr, 1.6fr, 0.7fr), size: 9.2pt, first: left, x: 4pt,
  )
}
#spatial-table(0.01) <num-spatial-table>

At $T=0.01$, the last spatial refinement yields an $L^2$ rate of $2.9494$ and a gradient rate of $1.9952$ for both schemes. The separately measured same-mesh temporal contributions stay below $0.05%$ of $D_0$ and $0.02%$ of $D_1$ over this range. On the finest tested mesh the $L^2$ temporal errors are $3.23 times 10^(-8)$ for LRIa and $5.92 times 10^(-8)$ for LRIb.

On the $m=32$ mesh, doubling the reference step count from 512 to 1024 changes the final velocity by $1.92 times 10^(-11)$ in $L^2$. The adjacent semidiscrete mesh differences are
$
   norm(u_(1/8)^"ref" (T)-u_(1/16)^"ref" (T)) & = 9.87664 times 10^(-4), \
   norm(u_(1/16)^"ref" (T)-u_(1/32)^"ref" (T)) & = 1.29025 times 10^(-4).
$ <num-reference-refinement>
We repeat the spatial comparison at $T=0.2$, where diffusion has reduced the velocity much further. The last $L^2$ rate at this time is $3.4496$ for both schemes, at velocity differences of $7.034 times 10^(-9)$ for LRIa and $7.033 times 10^(-9)$ for LRIb. The corresponding gradient rate is $2.0211$ for both schemes. On the $m=32$ mesh, doubling from 512 to 1024 reference steps changes the final velocity by $1.20 times 10^(-14)$.

#spatial-table(0.2) <num-spatial-late-table>

== Energy identity and interpretation

The implementation evaluates the full energy identity at every step. In mass-orthonormal coordinates it is
$
  cal(H)_n & =norm(y^n)^2+abs(S_h^n)^2, \
         0 & =cal(H)_n-cal(H)_(n-1)
             +sum_j (1-exp(-2tau lambda_j))abs(y_j^(n-1))^2 \
           & quad +norm(y^n-w)^2+abs(S_h^n-S_h^(n-1))^2
             +(2tau/T)abs(S_h^n)^2.
$ <num-energy-identity>
For the initial data @num-initial-data, the largest absolute one-step residual over both schemes and all temporal and spatial refinements is below $7.21 times 10^(-16)$ in double precision. The largest energy increment across the spatial runs is $-3.30 times 10^(-5)$. The boundary traces and divergence vanish by the conforming streamfunction construction. For the projected initial velocity on the three independently refined meshes, the relative skew residual is below $2.30 times 10^(-16)$.

Both $E_1$ and $D_1$ measure the gradients of the numerical nodes, including for LRIb.
On a fixed mesh the inverse inequality gives $E_1 (N)<=C h^(-1) E_0 (N)$, so first-order temporal convergence of these gradients is consistent with the velocity estimate.
For the exact Galerkin reference, @v3-t-main-theorem gives
$
  norm(nabla(v_h^n-U_h (t_n)))<=C h^(-1) norm(v_h^n-U_h (t_n))<=C tau/h.
$
Along @num-space-time-path this is $O(h)$ for either scheme. At fixed $tau$ the bound grows as $h$ decreases. The appendix proves that the first LRIb nodal gradient error can indeed diverge in that limit. The filtered gradient bound @v3-grad-stage and the nodal $L^2$ estimate @v3-final-nodal allow independent time and mesh refinement.


== Independent time and mesh refinement

To examine time accuracy while varying the spatial mesh independently, we retain the same unforced Dirichlet problem and use $m=4,8,16$, with $N=16,32,dots,2048$ on each mesh. The three spaces have 36, 196, and 900 velocity degrees of freedom. Every temporal error is measured against a step-refined integrating-factor Runge–Kutta solution of the semidiscrete equation on its own mesh. Define the error divided by the time step as
$
  cal(C)_ell (m,N)=tau^(-1)max_(0<=n<=N)
  norm(v_(h,ell)^n-U_h^"ref" (t_n)), quad ell in {a,b}.
$ <v3-num-independent-scaled-error>
This division by $tau$ does not change the ordinary $L^2$ inner product used in the computation. The table also records $tau/h^2$, with $h=1/m$ and $T=0.2$.

#let scaled-rows(m) = {
  let a = time-rows("LRIa", m)
  let b = time-rows("LRIb", m)
  assert(a.len() == b.len())
  let scaled(r) = fixed(float(r.velocity_error) / float(r.dt), 7)
  a.zip(b).map(((u, v)) => {
    assert(u.steps == v.steps and u.dt == v.dt)
    (u.cells, u.steps, u.dt_over_h2, scaled(u), scaled(v))
  })
}
#study-table(
  ([$m$], [$N$], [$tau/h^2$], [$cal(C)_a (m,N)$], [$cal(C)_b (m,N)$]),
  scaled-rows(4) + (table.hline(stroke: 0.3pt),) + scaled-rows(8)
    + (table.hline(stroke: 0.3pt),) + scaled-rows(16),
  [Independent variation of the time step and Dirichlet finite element mesh. The columns show maximum nodal velocity errors divided by $tau$. This finite experiment does not prove the unconditional convergence theorem.],
  (0.6fr, 0.7fr, 1.1fr, 1.4fr, 1.4fr), size: 9.3pt, x: 6pt, y: 4pt,
) <v3-num-independent-table>

The ratio $tau/h^2$ ranges from $0.0015625$ to $3.2$. The finest mesh includes cases with $tau>h^2$ at both $N=16$ and $N=32$. For $N>=32$, $cal(C)_a$ stays between $0.0326$ and $0.0573$, and $cal(C)_b$ between $0.0536$ and $0.0742$. From $N=1024$ to $N=2048$, the observed velocity orders in increasing mesh resolution are $0.9891$, $0.9884$, $0.9808$ for LRIa and $1.0105$, $1.0122$, $1.0222$ for LRIb.

Doubling the number of steps in the final references changes the sampled velocities by less than $7.36 times 10^(-11)$ in $L^2$ and $8.58 times 10^(-9)$ in the gradient norm. All test nodes are sampled. The largest one-step energy-identity residual in this comparison is below $6.18 times 10^(-16)$.


== Fixed-step boundary experiment

To isolate the effect in the appendix, fix $tau=0.002$ and $T=0.2$
while refining only the spatial mesh. Use $c u_0$ with the polynomial
velocity @v3-ob-data and $c in {1,1000}$. For each amplitude and each
mesh, integrate the corresponding Galerkin equation on $[0,tau]$ with
the integrating-factor Runge–Kutta reference method. For each of the
mass and gradient norms, the last two reference changes must be at
most $0.1%$ of the smallest of the three errors measured in that norm.

Let $w=E_h (tau)P_h (c u_0)$. We compare the two first nodes and this
common Stokes stage with $U_h^"ref" (tau)$ on their own mesh. Denote
their gradient errors by $g_"a"$, $g_"b"$ and $g_w$, respectively. The
stage contribution to the LRIb update can be isolated exactly,
$
  norm(nabla(v_(h,"b")^1-w))=tau(S_h^1/s_1) norm(nabla B_h (w,w)).
$ <num-b-load>
The stage changes linearly with $c$ and the load quadratically. The
reference solutions and the scalar factors are recomputed separately.
Across the ten runs with these polynomial data, the absolute one-step
energy residual is below $9.37 times 10^(-16)$.

#let bd-data = results("boundary_study")
#let bd-number(value) = {
  let x = float(value)
  if x == 0 { return [0] }
  let e = int(calc.floor(calc.log(calc.abs(x))))
  let y = calc.round(x / calc.pow(10.,e),digits:3)
  if e >= -1 and e <= 2 { return str(calc.round(x,digits:3-e)) }
  $#y times 10^(#e)$
}
#figure({
  set text(size: 8.9pt)
  show math.equation: set text(size: 8.9pt)
  table(
    columns: 7, align: right, stroke: none, inset: (x: 4pt, y: 4pt),
    table.hline(stroke: 0.8pt),
    table.header([$c$], [$m$], [$g_"a"$], [$g_w$], [$g_"b"$],
      [$norm(nabla B_h (w,w))$], [$norm(B_h (w,w))$]),
    table.hline(stroke: 0.4pt),
    ..("1","1000").map(c=>bd-data.filter(r=>r.amplitude==c).sorted(key: r => int(r.m)).map(r=>
      (r.amplitude,r.m,bd-number(r.a_grad),bd-number(r.w_grad),
      bd-number(r.b_grad),bd-number(r.grad_fb),bd-number(r.fb_l2)))).flatten(),
    table.hline(stroke: 0.8pt),
  )
},caption:[First-step gradient errors and the LRIb load at fixed $tau$.]) <num-boundary-test>


For $c=1$, the LRIb gradient error grows from $2.796 times 10^(-8)$
to $7.315 times 10^(-8)$ between $m=4$ and $32$, while $g_w$ stays
near $7.55 times 10^(-8)$ on the finer meshes. The mass norm of the
load changes by less than one percent between the two extreme meshes.
The gradient norm grows by about 24 percent. For $c=1000$ the same
separation is visible at a larger scale. These finite measurements
illustrate the different behavior of the two norms. The divergence
of the raw nodal gradient under refinement follows from the argument
in the appendix for sufficiently small fixed steps.

= Scope and hypotheses of the error estimates

#figure(
  {
    set text(size: 9.3pt)
    show math.equation: set text(size: 9.3pt)
    table(
      columns: (1.25fr, 2.3fr),
      align: left,
      inset: (x: 5pt, y: 5pt),
      stroke: none,
      table.hline(stroke: 0.8pt),
      table.header([Condition or estimate], [Status in the proof]),
      table.hline(stroke: 0.4pt),
      [Two dimensions, Stokes $H^2$ regularity],
      [Used for Stokes reconstruction and the uniform graph estimates.],
      [$u_0 in H^2 inter V$],
      [Controls the initial Stokes graph norm and the initial Galerkin time derivative.],
      [Exact divergence freedom, quasiuniformity and gradient approximation],
      [Yield the projection estimates. Cell averages and inverse estimates give the discrete Sobolev inequalities.],
      [Uniform graph bound for $U_h$ and $U'_h in L^2 (0,T;V)$],
      [Derived from the Galerkin equation and differentiated energy; not assumed.],
      [$f_h in H^1 (0,T;H)$ and bounded total variation],
      [Derived from those graph and time-derivative bounds.],
      [$H^1$ and $L^infinity$ bounds at the convection stages],
      [Follow by smoothing over the last step in the first-exit argument.],
      [$bb(P)((u dot nabla)u) in V$ or $D(A)$],
      [Not required for the first-order nodal velocity theorem.],
      [$u_t in L^infinity (0,T;H^2)$; a $W^(1,infinity)$-stable interpolant],
      [Neither is required.],
      [$tau<=kappa h^2$ or another step-to-mesh relation],
      [Not required for stability or the nodal error theorem.],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [Hypotheses and derived bounds for the velocity and scalar estimates.],
) <v3-assumptions-table>

The spatial estimates give $h^2$ in $L^2$ and $h$ in $H^1$. Higher spatial orders would require additional approximation and regularity estimates. The argument uses two-dimensional graph bounds. Estimating the physical pressure would require a specified recovery procedure.

The modified energy decays for every step size. The rectangle bound @v3-t-rectangle and the time variation of the force control the accumulated error without imposing a boundary condition on the force. Estimating the common recursion @v3-t-common-stage in $L^2$ and applying @v3-t-last-step once gives the required stage regularity.

The velocity and scalar converge at first order in time without a mesh condition. The gradient of $w_(h,n)=E_h (tau)v_h^(n-1)$ has rate $tau^(1/2)+h$ for both methods. LRIa has the same bound at the nodes. For LRIb the appendix rules out an unrestricted nodal gradient estimate even for polynomial initial data on the square.

#pagebreak(weak: true)
#heading(numbering: none)[Appendix. Boundary obstruction and local error bounds]

A polynomial initial velocity on the square distinguishes the gradient of the LRIb node from the gradient of its Stokes semigroup stage.

#statement[Proposition (a polynomial example on the square)][
  On $Omega=(0,1)^2$, define
  $
    X(x)=x^2 (1-x)^2, quad Y(y)=y^3 (1-y)^3, quad
    psi(x, y)=X(x)Y(y), \
    u_0=(partial_y psi,-partial_x psi)=(X Y',-X'Y).
  $ <v3-ob-data>
  Then $u_0$ is polynomial, divergence-free, and zero on the entire boundary. Nevertheless,
  $
    bb(P)((u_0 dot nabla)u_0) in.not V.
  $ <v3-ob-projection>
  Moreover, the first continuous LRIb-SAV node initialized by $(u_0,1)$ lies outside $V$ for every sufficiently small positive time step.
]

#proof[
  Let $w in H^2 (Omega)^2 inter V$ and $f=(w dot nabla)w$. Then $f in H_0^1 (Omega)^2$ since $w$ is bounded, $nabla w in L^4$ and $w$ has zero trace. Put $g=f-bb(P)f$. This gradient field is curl-free in distributions. For
  $
    phi=x^2-y^2, quad theta=2x y, quad
    nabla phi=(partial_y theta,-partial_x theta),
  $
  we have $(bb(P)f,nabla phi)=0$. If $bb(P)f in V$, then $g in H_0^1$ and integration by parts gives
  $
    (f,nabla phi)=(g,nabla phi)
    =integral_Omega (partial_x g_2-partial_y g_1)theta dif x=0.
  $ <v3-ob-zero-moment>
  But $nabla dot w=0$ and the no-slip condition give
  $
    -(f,nabla phi)=integral_Omega (w ⊗ w):nabla^2 phi dif x
    =2(norm(w_1)^2-norm(w_2)^2).
  $ <v3-ob-moment>
  Thus unequal component energies imply $bb(P)f in.not V$. More precisely, since $bb(P)f$ has the same $L^2$ curl as $f$, its weak tangential trace paired with $theta$ is
  $
    integral_Omega theta (partial_x f_2-partial_y f_1) dif x
    -(bb(P)f,nabla phi)=(f,nabla phi).
  $
  Here the tangent is $(-n_y,n_x)$. This Green identity detects the nonzero trace without any regularity assumption on the pressure correction.

  For @v3-ob-data, direct polynomial integration yields
  $
    integral_0^1 X^2 dif x=1/630, quad
    integral_0^1 (X')^2 dif x=2/105, \
    integral_0^1 Y^2 dif y=1/12012, quad
    integral_0^1 (Y')^2 dif y=1/770.
  $ <v3-ob-integrals>
  Therefore
  $
    norm(u_(0,1))^2=1/485100, quad
    norm(u_(0,2))^2=1/630630, \
    2(norm(u_(0,1))^2-norm(u_(0,2))^2)=1/1051050>0.
  $ <v3-ob-rational>
  This proves @v3-ob-projection.

  The actual first convection uses $w_tau=E_tau u_0$. Strong continuity in $L^2$ shows that the moment in @v3-ob-moment remains positive for $w_tau$ when $0<tau<tau_*$, for some $tau_*>0$. Since $w_tau in D(A)$, the same criterion gives
  $
    f_tau=bb(P)((w_tau dot nabla)w_tau) in.not V.
  $ <v3-ob-actual-force>
  Skew symmetry gives $(f_tau,w_tau)=0$, and the scalar elimination formula becomes
  $
    S^1=(1+tau/T+tau^2 s_1^(-2)norm(f_tau)^2)^(-1)>0, \
    v_"b"^1=w_tau-tau(S^1/s_1)f_tau.
  $ <v3-ob-first-node>
  If $v_"b"^1$ belonged to $V$, this identity and $w_tau in V$ would force $f_tau in V$, a contradiction.
]

The example applies on any interval on which the exact solution satisfies the strong-solution assumptions of the paper. The initial velocity itself belongs to $W^(2,p) inter V$ for every finite $p$. The obstruction uses no singular initial velocity: it comes from the tangential boundary trace created by the Leray projection.

#statement[Corollary (failure of a second-order local bound)][
  For @v3-ob-data and either continuous-space scheme initialized with exact data,
  $
    lim_(tau arrow 0^+) tau^(-2) norm(A^(-1/2)(v^1-u(tau)))=infinity.
  $ <v3-ob-local>
]
#proof[
  Write $f_0=B(u_0,u_0)$ and let $R_tau=E_tau$ for LRIa and $R_tau=I$ for LRIb. The leading frozen-force error is
  $
    D_tau f_0=lr((integral_0^tau E_r dif r-tau R_tau))f_0.
  $
  For each eigenvalue $lambda$, $D_tau (lambda)/tau^2$ tends to $lambda/2$ for LRIa and $-lambda/2$ for LRIb. Consequently Fatou's lemma in an orthonormal Stokes eigenbasis $(phi_j)$ gives
  $
    liminf_(tau arrow 0^+) tau^(-4) norm(A^(-1/2)D_tau f_0)^2
    >=1/4 sum_j lambda_j abs((f_0,phi_j))^2=infinity,
  $
  since @v3-ob-projection says $f_0 in.not D(A^(1/2))$.

  It remains to compare with the actual step. By the pairing estimate in @v3-t-refined-lipschitz and the uniform graph bounds,
  $norm(F(u(r))-f_0)_(-1)<=C norm(u(r)-u_0)<=C r$.
  In the mild formula the resulting remainder is $O(tau^2)$ in the same norm. For LRIb the shift of the argument adds at most
  $C tau norm((E_tau-I)u_0)<=C tau^2$.
  Finally @v3-t-scalar-recurrence gives $abs(S^1/s_1-1)<=C tau^2$ because $norm(x_0)<=C tau$, and both actual forces are bounded in $H$. The scalar correction therefore costs only $O(tau^3)$. These bounded remainders after division by $tau^2$ prove @v3-ob-local.
]

#statement[Proposition (failure of an unrestricted nodal gradient estimate)][
  Consider the exactly divergence-free conforming finite element family of this paper. For the initial datum @v3-ob-data and every fixed admissible $tau=T/N$ with $0<tau<tau_*$,
  $
    v_(h,"b")^1 arrow v_"b"^1 " in " L^2,
    quad norm(nabla(v_(h,"b")^1-u(tau))) arrow infinity
    " as " h arrow 0.
  $ <v3-ob-fe-limit>
  Hence a nodal gradient error bound uniform in independently small $h$ and $tau$ is impossible for this solution class. There are also joint sequences $h_k,tau_k arrow 0$ along which the accumulated nodal gradient error does not converge to zero.
]

#proof[
  Fix $tau$ and put $w_(h,tau)=E_h (tau)P_h u_0$. By @v3-sp-linear-flow, $norm(w_(h,tau)-w_tau)<=C h^2 norm(A u_0)$. Comparing with $R_h w_tau$ and using the inverse inequality as in @v3-sp-spatial-error gives convergence in $H^1$. Also $norm(A_h w_(h,tau))<=norm(A_h P_h u_0)<=C$ by @v3-sp-initial-graph. Thus $norm(w_(h,tau))_(L^infinity)<=C$ by @v3-sp-discrete-sobolev. For $d=w_(h,tau)-w_tau$,
  $
    & norm((w_(h,tau) dot nabla)w_(h,tau)-(w_tau dot nabla)w_tau) \
    & quad <=C norm(nabla d)+norm(d)_(L^4)norm(nabla w_tau)_(L^4) arrow 0.
  $ <v3-ob-fe-convection>
  For any $g in L^2$, $P_h g=P_h bb(P)g arrow bb(P)g$ in $L^2$, by best approximation on $V$ and density in $H$. Contractivity and @v3-ob-fe-convection therefore give $B_h (w_(h,tau),w_(h,tau)) arrow f_tau$. The scalar formula and the velocity update prove the first assertion of @v3-ob-fe-limit.

  If a subsequence of $v_(h,"b")^1$ had bounded $H^1$ norm, it would have a weak limit in the closed space $V$. Its strong $L^2$ limit is $v_"b"^1 in.not V$, which is impossible. Thus its gradient norm tends to infinity. Subtracting the fixed exact velocity $u(tau) in V$ proves the second assertion.

  In particular, for any finite-valued function $rho(tau)$ and any $m>0$, no estimate
  $
    (tau sum_(n=1)^N
      norm(nabla(v_(h,"b")^n-u(t_n)))^2)^(1/2)
    <=C(rho(tau)+h^m)
  $ <v3-ob-impossible-bound>
  can hold with $C$ independent of $h$ and $tau$: its first term already contradicts @v3-ob-fe-limit at fixed $tau$. Finally, choose admissible $tau_k=T/N_k arrow 0$ with $tau_k<tau_*$ and then choose $h_k arrow 0$ so small that
  $
    sqrt(tau_k)norm(nabla(v_(h_k,"b")^1-u(tau_k)))>=1.
  $ <v3-ob-diagonal>
  The accumulated nodal gradient error does not vanish along this joint sequence.
]

This proves an obstruction to unrestricted nodal gradient convergence. It asserts no optimal rates and remains compatible with the semigroup-stage gradient and first-order nodal $L^2$ bounds.


#heading(numbering: none)[Contributions]

The author proposed the two LRI–SAV updates and studied their consistency.
GPT (6.2 Astra and 6.3 Astra) contributed to the development of the
stability and convergence analysis for the no-slip problem. It derived
the joint energy balance and developed the common-stage argument that
compares both methods with the same unfiltered Galerkin solution.
It used a spectral rectangle estimate for the accumulated force error
and a single Stokes step to control the nonlinear stages. It also
developed the comparison of continuous and discrete Stokes flows and
the boundary argument explaining why the LRIb gradient estimate applies
to the filtered stage.

GPT helped write and revise the manuscript, implemented the clamped
Hermite streamfunction finite elements and both time integrators in
Julia, carried out the refinement experiments, and formalized the
stability, error and boundary arguments in Lean.

#heading(numbering: none)[References]
#set text(size: 9.4pt)
#set par(first-line-indent: 0pt, leading: 0.45em)

[1] Li, B., Ma, S., and Schratz, K. A semi-implicit exponential low-regularity integrator for the Navier–Stokes equations. *SIAM Journal on Numerical Analysis*, 60(4), 2273–2292, 2022. #link("https://doi.org/10.1137/21M1437007")[doi:10.1137/21M1437007].

[2] Shen, J., Xu, J., and Yang, J. The scalar auxiliary variable (SAV) approach for gradient flows. *Journal of Computational Physics*, 353, 407–416, 2018. #link("https://doi.org/10.1016/j.jcp.2017.10.021")[doi:10.1016/j.jcp.2017.10.021].

[3] Ma, S. A second-order energy-stable low-regularity integrator for the Navier–Stokes equations. Preprint, 2026. #link("https://arxiv.org/abs/2610.05045")[arXiv:2610.05045].

[4] Guzmán, J., and Neilan, M. Inf-sup stable finite elements on barycentric refinements producing divergence-free approximations in arbitrary dimensions. *SIAM Journal on Numerical Analysis*, 56(5), 2826–2844, 2018. #link("https://doi.org/10.1137/17M1153467")[doi:10.1137/17M1153467].

[5] Heywood, J. G., and Rannacher, R. Finite element approximation of the nonstationary Navier–Stokes problem. I. Regularity of solutions and second-order error estimates for spatial discretization. *SIAM Journal on Numerical Analysis*, 19(2), 275–311, 1982. #link("https://doi.org/10.1137/0719018")[doi:10.1137/0719018].

[6] Burman, E., Hansbo, P., and Larson, M. G. Cut Bogner-Fox-Schmit elements for plates. *Advanced Modeling and Simulation in Engineering Sciences*, 7, article 27, 2020. #link("https://doi.org/10.1186/s40323-020-00164-3")[doi:10.1186/s40323-020-00164-3].
