// Self-contained English manuscript. No external packages, images, or bibliography files.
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
  *#name* #body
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
  *Abstract.* We study two low-regularity exponential integrators with a scalar auxiliary variable for the two-dimensional incompressible Navier–Stokes equations with no-slip boundary conditions. The first scheme, LRIa-SAV, applies the Stokes semigroup to the convective force. The second, LRIb-SAV, evaluates convection at the velocity after the Stokes semigroup step. For initial data in the domain of the Stokes operator and conforming, exactly divergence-free finite elements satisfying the stated Fortin estimates, both schemes have maximum nodal velocity error $O(tau+h^2)$ in $L^2$ and scalar error $O(tau)$. The constants are independent of the time step $tau$ and mesh size $h$. The proof controls accumulated time-discretization defects and uses a fractional-norm bound at the stages where convection is evaluated. Both schemes have an exact modified-energy balance for every positive step. For both methods, the gradient of $E_h(tau)v_h^(n-1)$ converges at rate $O(tau^(1/2)+h)$. The same rate holds for the gradient of the LRIa node $v_h^n$. For LRIb, a polynomial no-slip initial velocity on the square gives a nodal gradient error that diverges under mesh refinement at a fixed, sufficiently small time step.

  *Keywords:* #article-keywords.join("; ").
]

= Introduction and main result

We study two time discretizations of the unforced two-dimensional Navier–Stokes equations with no-slip boundary data. Each couples a Stokes semigroup step to a scalar auxiliary variable (SAV). At a velocity $v$, LRIa uses $E_tau B(v,v)$ and LRIb uses $B(E_tau v,E_tau v)$, where $E_tau$ is the Stokes semigroup over one time step. This difference affects the boundary regularity of the numerical nodes. We show that both placements nevertheless give first-order velocity convergence in the nodal $L^2$ norm, uniformly in the finite element mesh.

The essential change in the analysis is to estimate the accumulated consistency error. Under Dirichlet conditions, a projected convection field need not have zero tangential trace. A strong local defect bound of order $tau^2$ is therefore an inappropriate starting assumption for a general smooth no-slip solution. Nevertheless, the endpoint-quadrature defects contain a difference of semigroup operators. Summation by parts retains that structure and gives an accumulated $L^2$ defect of order $tau$. The necessary time variation of the nonlinear force follows from the Navier–Stokes equation and $H^2$ initial data; it is not imposed as an independent high-order regularity assumption.

The scalar auxiliary variable gives an unconditional energy bound, but that fact alone is not a nonlinear convergence theorem. We complete the argument in two stages. First, a fractional norm controls LRIa time nodes and the LRIb stages $E_tau v^n$ uniformly in the mesh. Second, these bounds make the convection locally Lipschitz from the velocity $L^2$ norm into the energy dual space. An integrable semigroup kernel and the scalar error equation then prove the sharp nodal estimate.

#block(breakable: false)[
  #statement[Theorem A (principal fully discrete conclusion)][
    Consider the two-dimensional unforced Dirichlet problem below with $u_0 in D(A)$. Let the finite element spaces satisfy @v3-sp-fortin-commute and @v3-sp-fortin-bounds on a shape-regular, quasiuniform mesh, and assume the Dirichlet Stokes estimate @v3-stokes-h2. Initialize either LRI-SAV variant by $v_h^0=P_h u_0$, $S_h^0=1$. Then
    $
      max_(0<=n<=N)norm(v_h^n-u(t_n))<=C(tau+h^2),
      quad max_(0<=n<=N)abs(S_h^n-exp(-t_n/T))<=C tau.
    $ <v3-main-error>
    The constant is independent of $h$, $tau=T/N$, and $N$. There is no time-step/mesh-ratio condition. The viscosity is fixed and positive. Each method also satisfies the exact unconditional energy identity proved below.
  ]
]

The spatial velocity estimate @v3-sp-spatial-error supplies the $h^2$ term. The accumulated-defect estimate uses the time variation of the projected force in $L^2$. The spatial argument uses $H^2$ Stokes regularity and Fortin stability at $p=2,4$.

The gradient conclusions are stated separately. For LRIa, the nodal gradient error is $O(tau^(1/2)+h)$. For both methods this order holds for the gradient of $E_h(tau)v_h^(n-1)$. For LRIb, a full no-slip finite element node need not have a uniform $H^1$ limit as $h$ tends to zero with $tau$ fixed. Appendix A establishes this obstruction by exhibiting smooth initial data for which the first continuous LRIb node has nonzero tangential trace.

Related low-regularity constructions and their motivation are described by Li, Ma, and Schratz.#cite(1) Their semi-implicit nonlinear update differs from the two SAV methods studied here. The proof below analyzes the latter directly. The SAV construction itself is consistent with the general framework of Shen, Xu, and Yang.#cite(2)

= Dirichlet problem and notation

Let $Omega subset RR^2$ be a bounded convex polygon on which the stationary Dirichlet Stokes problem has $H^2$ regularity. The time-only argument also applies on a smooth bounded domain having that estimate. Fix $nu>0$ and a final time $T>0$. We consider
$
  partial_t u-nu Delta u+(u dot nabla)u+nabla p & =0,
                                                  quad nabla dot u=0, && "in" Omega times (0,T], \
                                              u & =0,                 && "on" partial Omega times (0,T], \
                                           u(0) & =u_0.               &&
$ <v3-pde>
All norms and inner products without subscripts are the ordinary, unnormalized $L^2 (Omega)^2$ norm and inner product. Set
$
  H & ={v in L^2 (Omega)^2:nabla dot v=0, quad v dot n=0 "weakly on" partial Omega}, \
  V & =H_0^1 (Omega)^2 inter H, \
  A & =-nu bb(P)Delta, quad D(A)=H^2 (Omega)^2 inter V,
$ <v3-spaces>
where $bb(P)$ is the orthogonal Leray projection onto $H$. We assume the Stokes estimate
$
  norm(v)_(H^2)<=C norm(A v), quad v in D(A).
$ <v3-stokes-h2>
The positive, self-adjoint operator $A$ has $D(A^(1/2))=V$, and
$
  norm(A^(1/2)v)^2=nu norm(nabla v)^2, quad E(t)=exp(-t A).
$ <v3-stokes-half>
Its positive spectral lower bound permits homogeneous graph norms. Constants may depend on $nu$, $Omega$, $T$, the initial data, and the fixed mesh-family constants. They are not claimed to remain bounded as $nu$ tends to zero.

For zero-trace solenoidal arguments define
$
  b(a,b,c)=((a dot nabla)b,c), quad
  B(a,b)=bb(P)((a dot nabla)b).
$ <v3-convection>
Integration by parts gives $b(a,b,c)=-b(a,c,b)$ and $b(a,b,b)=0$. On an exactly divergence-free discrete kernel, the skew-symmetrized convection form agrees with $b$. With $F(t)=B(u(t),u(t))$, the projected equation and mild formula are
$
  u_t+A u+F=0, \
  u(t+tau)=E(tau)u(t)-integral_0^tau E(tau-r)F(t+r) dif r.
$ <v3-mild>
The analysis does not identify $A bb(P)f$ with $-nu bb(P)Delta f$ for an arbitrary smooth field $f$: membership in the generator domain must first be checked. No such identification is needed in the proof.

We take $u_0 in D(A)$ throughout. We estimate the velocity and auxiliary scalar. Estimating the pressure would also require a pressure recovery procedure.


= Both SAV schemes and unconditional stability

== Continuous and finite element realizations

Let $t_n=n tau$, $tau=T/N$, and $s(t)=exp(-t/T)$, so that $s_n=s(t_n)>0$ and $s_n^(-1)<=exp(1)$. The exact SAV is $s(t)$ and its normalized coefficient is one. The exact extended system uses $S'(t)=-S(t)/T+s(t)^(-1)b(u,u,u)$; the last term vanishes by skew symmetry.

For a finite element realization, take $V_h subset V$, and define the orthogonal projector $P_h:L^2 (Omega)^2 arrow V_h$ and the discrete operators by
$
        (A_h v_h,chi_h) & =nu(nabla v_h, nabla chi_h), \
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
  (S^n-S^(n-1))/tau & =-S^n/T+s_n^(-1)(f_(ell,n),v^n).
$ <both-schemes>
The force choices in @both-filters define LRIa-SAV and LRIb-SAV, respectively. A standard initialization is $S^0=1$ and, in finite elements, $v_h^0=P_h u_0$.

Both fully discrete updates belong to $V_h subset H_0^1 (Omega)^2$ and enforce homogeneous Dirichlet data at every node. In the continuous realization, LRIa has an outer smoothing step. The unmodified continuous LRIb update is naturally an $H$-valued update: its projected nonlinear term need not have zero tangential trace. Thus its time-only $L^2$ estimate must not be described as a proof that every continuous LRIb time node belongs to $V$. This issue does not occur for the conforming fully discrete velocities.

== Scalar elimination and unique solvability

#statement[Proposition (one explicit scalar solve)][
  Given the preceding numerical values, define $f=f_(ell,n)$ and $w=w_n$. Then the scheme has the unique solution
  $
    S^n=(S^(n-1)+tau s_n^(-1)(f,w)) /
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

Let $X_h subset H_0^1 (Omega)^2$ and $Q_h subset L_0^2 (Omega)$ be finite element spaces on a shape-regular, quasiuniform mesh of size $h$. Assume
$
  nabla dot X_h subset Q_h, quad
  nabla dot Pi_h v=P_(Q_h)(nabla dot v),
$ <v3-sp-fortin-commute>
where $P_(Q_h)$ is the $L^2$ projection onto $Q_h$. The Fortin map satisfies the approximation and stability estimates
$
  norm(v-Pi_h v)+h norm(nabla(v-Pi_h v)) & <=C h^s norm(v)_(H^s), quad 1<=s<=2, \
                  norm(Pi_h v)_(W^(1,p)) & <=C_p norm(v)_(W^(1,p)), quad 1<p<infinity.
$ <v3-sp-fortin-bounds>
The argument below uses $p=2$ and $p=4$. Define
$
  V_h={v_h in X_h:(nabla dot v_h,q_h)=0 quad "for all" quad q_h in Q_h}.
$ <v3-sp-kernel>
The inclusion in @v3-sp-fortin-commute implies $V_h subset V$ and $Pi_h V subset V_h$. Thus every velocity in $V_h$ is exactly divergence-free and satisfies the full zero trace. Ordinary continuous-pressure Taylor–Hood and MINI spaces do not automatically realize this inclusion; the selected family must satisfy @v3-sp-fortin-commute and @v3-sp-fortin-bounds. Stable exactly divergence-free constructions on barycentric refinements are discussed in reference #cite(3).

Let $P_h:L^2 (Omega)^2 arrow V_h$ be the orthogonal $L^2$ projection. Define the discrete Stokes and convection operators by
$
        (A_h v_h,w_h) & =nu(nabla v_h, nabla w_h), \
  (B_h (a_h,b_h),w_h) & =((a_h dot nabla)b_h,w_h), quad a_h,b_h,w_h in V_h.
$ <v3-sp-operators>
The divergence correction in the skew convection form vanishes on $V_h$. In particular, $(B_h (a_h,b_h),b_h)=0$. The ordinary $L^2$ inner product is used throughout. All constants below may depend on the fixed viscosity, domain, final time, and mesh regularity, but are independent of $h$.

== Projection estimates and discrete Sobolev inequalities

Define the Stokes projection $R_h:V arrow V_h$ by
$
  nu(nabla R_h v, nabla w_h)=nu(nabla v, nabla w_h), quad w_h in V_h.
$ <v3-sp-ritz>
#statement[Lemma (projection and inverse estimates)][
  The Fortin approximation properties and stationary Stokes regularity imply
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
  Orthogonality and the Fortin approximation give the $H^1$ part of @v3-sp-ritz-error. For $e=v-R_h v$, solve $A z=e$. Exact divergence freedom and Stokes regularity yield
  $
    norm(e)^2=nu(nabla e, nabla(z-Pi_h z))
    <=C h norm(nabla e)norm(e),
  $
  proving the $L^2$ estimate. Since $Pi_h v in V_h$,
  $P_h v-Pi_h v=P_h (v-Pi_h v)$; hence the inverse inequality and the order-$h$ approximation give
  $
    norm(nabla(P_h v-Pi_h v))
    <=C h^(-1)norm(v-Pi_h v)<=C norm(v)_(H^1).
  $
  Fortin stability proves the first part of @v3-sp-projection-stability, initially on $D(A)$ and then on $V$ by density. Its second part follows by testing against $V_h$ and integrating by parts. Finally, the variational definition of $A_h$ and the finite element inverse inequality give @v3-sp-inverse.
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
  Set $g_h=A_h v_h$ and reconstruct $v=A^(-1)g_h$. Then $R_h v=v_h$ and $norm(v)_(H^2)<=C norm(g_h)$. Write $a=norm(v_h)$ and $b=norm(g_h)$. The projection and inverse estimates imply
  $
    norm(v)<=a+C h^2 b<=C a, quad h^2 b<=C a.
  $ <v3-sp-reconstruction-l2>
  The continuous Agmon inequality bounds $norm(v)_(L^infinity)$ by $C a^(1/2)b^(1/2)$. To control the Fortin error $r=v-Pi_h v$, use the two-dimensional Gagliardo–Nirenberg inequality and the $W^(1,4)$ stability in @v3-sp-fortin-bounds:
  $
    norm(r)_(L^infinity) & <=C norm(r)^(1/3)norm(r)_(W^(1,4))^(2/3) \
                         & <=C(h^2 b)^(1/3)norm(v)_(W^(1,4))^(2/3).
  $ <v3-sp-fortin-gn>
  Continuous interpolation gives $norm(v)_(W^(1,4))<=C norm(v)^(1/4)norm(v)_(H^2)^(3/4)$. Consequently,
  $
    norm(r)_(L^infinity)
    <=C h^(2/3)a^(1/6)b^(5/6)
    <=C a^(1/2)b^(1/2),
  $ <v3-sp-fortin-linfty>
  where the last step uses $h^2b<=C a$. The remaining discrete difference satisfies
  $
    norm(v_h-Pi_h v)_(L^infinity)
    <=C h^(-1)norm(v_h-Pi_h v)
    <=C h b<=C a^(1/2)b^(1/2).
  $ <v3-sp-discrete-remainder>
  Decomposing $v_h=v+(Pi_h v-v)+(v_h-Pi_h v)$ proves the first estimate in @v3-sp-discrete-sobolev. Thus it follows from finite-$p$ Fortin stability without a maximum-norm interpolation hypothesis.

  To obtain the gradient estimate, first use the stability of $P_h$:
  $
    nu norm(nabla v)^2 & =(g_h,v)=(g_h,P_h v) \
                       & =nu(nabla v_h, nabla P_h v)
                         <=C nu norm(nabla v_h)norm(nabla v).
  $ <v3-sp-reconstruction-h1>
  Poincaré's inequality therefore gives $norm(v)_(H^1)<=C norm(nabla v_h)$. Fortin stability and continuous interpolation imply
  $
    norm(nabla Pi_h v)_(L^4)
    <=C norm(v)_(H^1)^(1/2)norm(v)_(H^2)^(1/2)
    <=C norm(nabla v_h)^(1/2)b^(1/2).
  $
  For the discrete remainder, the $L^4$ inverse estimate, the $H^1$ projection errors, and @v3-sp-inverse give
  $
    norm(nabla(v_h-Pi_h v))_(L^4) & <=C h^(-1/2)norm(nabla(v_h-Pi_h v)) \
                                  & <=C h^(1/2)b
                                    <=C norm(nabla v_h)^(1/2)b^(1/2).
  $
  Adding the two terms proves the second estimate in @v3-sp-discrete-sobolev. The proof concerns discrete graph norms and makes no assertion that an arbitrary conforming finite element function is globally $H^2$.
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
      sup_(0<=t<=T)(norm(U_h (t))_(H^1)+norm(A_h U_h (t))+norm(U'_h (t)))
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
    1/2 dif/(dif t)norm(U_h)^2+nu norm(nabla U_h)^2=0.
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
    1/2 dif/(dif t)norm(w_h)^2+nu norm(nabla w_h)^2 & =-b(w_h,U_h,w_h), \
                                abs(b(w_h,U_h,w_h)) & <=C norm(nabla U_h)norm(w_h)norm(nabla w_h) \
                                                    & <=nu/2 norm(nabla w_h)^2
                                                      +C_nu norm(nabla U_h)^2 norm(w_h)^2.
  $ <v3-sp-differentiated-energy>
  The coefficient $norm(nabla U_h)^2$ is uniformly integrable by @v3-sp-continuous-energy. Gronwall's inequality therefore proves
  $
    sup_(0<=t<=T)norm(w_h (t))^2
    +integral_0^T norm(nabla w_h (t))^2 dif t<=C.
  $ <v3-sp-w-bound>
  Testing the Galerkin equation with $U_h(t)$ now yields a pointwise $H^1$ estimate:
  $
    nu norm(nabla U_h (t))^2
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
               & <=C(norm(nabla w_h)^(1/2)+norm(nabla w_h)).
  $ <v3-sp-force-derivative>
  Here @v3-sp-discrete-sobolev, @v3-sp-uniform-graph, and Ladyzhenskaya's inequality were used. Writing $g(t)=norm(nabla w_h (t))$, we obtain
  $
    integral_0^T norm(f'_h)^2 dif t
    <=C integral_0^T (g+g^2)dif t
    <=C(T^(1/2)norm(g)_(L^2)+norm(g)_(L^2)^2)<=C.
  $
  Cauchy–Schwarz yields the total-variation bound. This is an $H$-valued time estimate; it does not assert that the projected convection has zero tangential trace.
]

== Spatial approximation of the velocity

#block(breakable: false)[
  #statement[Lemma (uniform spatial velocity error)][
    For $u_0 in D(A)$, the semidiscrete velocity initialized by $P_h u_0$ satisfies
    $
      sup_(0<=t<=T)norm(u(t)-U_h (t))<=C h^2, quad
      sup_(0<=t<=T)norm(u(t)-U_h (t))_(H^1)<=C h.
    $ <v3-sp-spatial-error>
    The constant is uniform in $h$ and may depend on the initial data, domain, viscosity, final time, and mesh regularity.
  ]
]


#proof[
  We first compare the linear Stokes solution operators on $H$. Write $K=A^(-1)$ and $K_h=A_h^(-1)P_h$, and extend $E_h(t)$ to $H$ by $tilde(E)_h(t)=E_h(t)P_h$. The Ritz identity implies $K_h=R_h K$ and hence $norm(K_h-K)_(H arrow H)<=C h^2$. Put
  $
    G(t)=integral_0^t E(r) dif r, quad G_h(t)=integral_0^t tilde(E)_h(r) dif r.
  $
  We claim that $norm(G_h(t)-G(t))_(H arrow H)<=C h^2$ uniformly in $t$. On the complexification of $H$, set $cal(R)(z)=K(I+z K)^(-1)$ and define $cal(R)_h(z)$ analogously using $K_h$. For $abs(arg z)<=theta$, where $pi/2<theta<pi$ is fixed, spectral calculus for nonnegative operators bounds both inverse factors in
  $
    cal(R)_h(z)-cal(R)(z)=(I+z K_h)^(-1)(K_h-K)(I+z K)^(-1)
  $
  by a constant depending only on $theta$. The Laplace transform of $G_h-G$ is $(cal(R)_h-cal(R))/z$. For $t>0$, invert it on the two rays $arg z=plus.minus theta$, $abs(z)>=1/t$, joined by the arc $abs(z)=1/t$, $abs(arg z)<=theta$. For a positive Stokes eigenvalue $mu$, the scalar identity $1/(z(z+mu))=mu^(-1)(1/z-1/(z+mu))$ reduces this formula to the usual contour inversion for exponentials.#cite(6) The spectral theorem then gives the operator formula. The integral of $abs(exp(z t))/abs(z)$ against arc length is bounded uniformly in $t$: the arc contributes at most $2 theta exp(1)$ and each ray at most $integral_1^infinity (exp(r cos theta)/r) dif r$. This proves the claim, with $G_h(0)=G(0)=0$ at the initial time.

  Since $K-G(t)=E(t)K$ and $K_h-G_h(t)=E_h(t)K_h$, the initial-data difference equals
  $
    (tilde(E)_h(t)-E(t))u_0
    = E_h(t)(P_h-R_h)u_0 + (K_h-K-G_h(t)+G(t))A u_0.
  $
  Its norm is at most $C h^2 norm(A u_0)$ by contractivity, best approximation, and @v3-sp-ritz-error.

  For the exact solution put $f=B(u,u)$. The continuous counterparts of @v3-sp-uniform-graph and @v3-sp-force-bv give a bounded $H^2$ norm of $u$ and $f' in L^1(0,T;H)$. Indeed, applying the differentiated energy estimate @v3-sp-differentiated-energy to Stokes spectral Galerkin approximations gives bounds for the time derivative in $L^infinity(0, T; H) inter L^2(0,T;V)$. The continuous Agmon inequality and @v3-stokes-h2 give the graph bound as in @v3-sp-graph-absorption. Passing to the strong solution and applying the product estimate in @v3-sp-force-derivative gives the asserted force variation. Interpolating continuity in $H$ with the uniform $H^2$ bound gives continuity in $H^s$ for $1<s<2$. In two dimensions this identifies the initial force as $f(0)=B(u_0,u_0)$ in $H$. Write $D(t)=G_h(t)-G(t)$. Integration by parts expresses the common-force convolution as
  $
    integral_0^t (tilde(E)_h(t-r)-E(t-r)) f(r) dif r
    =D(t)f(0)+integral_0^t D(t-r)f'(r) dif r.
  $
  Both terms are $O(h^2)$ uniformly on $[0,T]$.

  It remains to control the difference in the convection forces in the two mild solutions. Put $e=U_h-u$. Pairing $B_h(U_h,U_h)-P_h f$ with $chi_h in V_h$ and integrating by parts gives
  $-b(e,chi_h,U_h)-b(u,chi_h,e)$. Its absolute value is at most
  $(norm(U_h)_(L^infinity)+norm(u)_(L^infinity))norm(e)norm(nabla chi_h)$.
  The graph and Agmon bounds thus control the discrete energy-dual norm of the force difference by $C norm(e)$. The spectral bound $norm(A_h^(1/2)E_h(r))<=C r^(-1/2)$ in the mild equation now yields
  $
    norm(e(t))<=C h^2+C integral_0^t (t-r)^(-1/2)norm(e(r)) dif r.
  $
  Iterating this inequality once convolves the kernel with itself, giving the constant $pi$. Ordinary Gronwall then gives $sup_t norm(e(t))<=C h^2$. Finally, $U_h-R_h u$ has $L^2$ norm of order $h^2$. The mesh inverse inequality controls its $H^1$ norm by $C h$, and @v3-sp-ritz-error controls $R_h u-u$ by the same order.
]

For related estimates on spatial Navier–Stokes approximation and initial-time regularity, see Heywood and Rannacher.#cite(4)

For any nodal approximation $v_h^n$, the spatial and temporal errors separate as
$
  max_n norm(v_h^n-u(t_n))
  <=max_n norm(v_h^n-U_h (t_n))+C h^2.
$ <v3-sp-error-transfer>
The corresponding spatial contribution to an accumulated gradient estimate satisfies
$
  (nu tau sum_(n=1)^N norm(nabla(U_h (t_n)-u(t_n)))^2)^(1/2)<=C h.
$ <v3-sp-gradient-transfer>
Thus the base spatial orders remain $h^2$ and $h$. Using the actual semidiscrete trajectory avoids a residual involving $R_h partial_t u$ and supplies the mesh-independent graph and force-variation estimates needed for the temporal analysis.


= Temporal convergence without a mesh restriction

== A common operator framework

Write $L=A$ for the Dirichlet Stokes operator and $cal(B)=B$ in the continuous realization, or $L=A_h$ and $cal(B)=B_h$ in the Galerkin realization. Let
$
  E_t=exp(-t L), quad E=E_tau,
  quad U'+L U+cal(B)(U,U)=0,
$ <v3-t-reference-ode>
and write $U_n=U(t_n)$ and $f(t)=cal(B)(U(t),U(t))$. In the Galerkin case, $U=U_h$ is the actual semidiscrete trajectory from the preceding section. The estimates proved there give
$
  sup_(0<=t<=T)(norm(U(t))+norm(L U(t))+norm(U'(t)))
  +sup_(0<=t<=T)norm(f(t))
  +integral_0^T norm(f'(t))dif t<=M.
$ <v3-t-reference-bounds>
The continuous analogues follow from the same two-dimensional energy and differentiated-energy argument for $u_0 in D(A)$. The temporal proof uses precisely @v3-t-reference-bounds, together with the continuous or discrete Agmon and trilinear estimates. In the Galerkin case their constants are independent of $h$, as established in @v3-sp-discrete-sobolev, @v3-sp-uniform-graph, and @v3-sp-force-bv. In particular, no bound on $U'$ in $H^2$ and no zero-trace condition on $f$ is imposed.

The operator $L$ is positive and self-adjoint, with a spectral lower bound independent of $h$. Define
$
  norm(g)_(-1)=norm(L^(-1/2)g), quad
  norm(v)_X=norm(L^beta v), quad 1/2<beta<1,
  quad gamma=1-beta.
$ <v3-t-fractional-space>
The viscosity is included in these graph norms. One fixed choice, such as $beta=3/4$, suffices throughout.

#statement[Lemma (fractional graph embedding)][
  Uniformly in the Galerkin dimension,
  $
    norm(v)_(L^infinity)+norm(v)_(H^1)<=C_beta norm(v)_X,
  $ <v3-t-fractional-embedding>
  and
  $
    norm(cal(B)(a,b))<=C_beta norm(a)_X norm(b)_X.
  $ <v3-t-bilinear-X>
  Moreover,
  $
    norm(L^beta E_t)_(H arrow H)<=C_beta t^(-beta),
    quad norm(E_t g)<=C t^(-1/2)norm(g)_(-1).
  $ <v3-t-smoothing>
]
#proof[
  Let $lambda_0>0$ be a common spectral lower bound, and let $P_k$ project onto the spectral band $[2^k lambda_0,2^(k+1)lambda_0)$. The Agmon inequality gives
  $
    norm(P_k v)_(L^infinity)
    <=C(2^k lambda_0)^(1/2)norm(P_k v).
  $
  Summing the bands and applying Cauchy–Schwarz,
  $
    norm(v)_(L^infinity)
    <=C sum_(k>=0)(2^k lambda_0)^(1/2-beta)norm(L^beta P_k v)
    <=C_beta norm(L^beta v).
  $
  The squared weights are summable because $beta>1/2$. The $H^1$ bound follows from the spectral comparison of $L^(1/2)$ and $L^beta$. This proof is uniform in the number of bands. The product estimate follows from
  $ norm(cal(B)(a,b))<=norm(a)_(L^infinity)norm(nabla b). $
  The smoothing bounds follow directly from spectral calculus. In particular, the kernel $t^(-beta)$ is integrable because $beta<1$.
]

== Accumulated consistency of LRIa

Define the exact-input velocity defect by
$
  U_n=E U_(n-1)-tau E f(t_(n-1))+R_(a,n),
$ <v3-t-a-defect>
and its accumulated version by
$
  chi_(a,n)=sum_(k=1)^n E^(n-k)R_(a,k).
$ <v3-t-a-accumulated>

#statement[Lemma (spectral cancellation and accumulated LRIa defects)][
  Under @v3-t-reference-bounds,
  $
    max_n norm(chi_(a,n))<=C tau,
    quad max_n norm(chi_(a,n))_X<=C_beta tau^(1-beta).
  $ <v3-t-a-accumulated-bound>
  No membership of $f$ in $D(L^(1/2))$ or $D(L)$ is required.
]
#proof[
  Set
  $
    Q_a=tau E-L^(-1)(I-E),
    quad K_m=sum_(ell=0)^(m-1)E^ell Q_a.
  $ <v3-t-a-kernel>
  At a spectral value $lambda$, with $x=tau lambda$, the multiplier of $K_m$ is exactly
  $
    K_m (lambda)
    =tau(1/(exp(x)-1)-1/x)(1-exp(-m x)).
  $ <v3-t-a-multiplier>
  The expression in parentheses is bounded in absolute value by $C min(1, x^(-1))$. Thus, for every fixed $0<=omega<1$,
  $
    norm(L^omega K_m)_(H arrow H)<=C_omega tau^(1-omega),
  $ <v3-t-kernel-bound>
  uniformly in $m$ and in the spectrum of $L$.

  The exact mild equation splits the one-step defect into
  $
    R_(a,n)=Q_a f(t_(n-1))+cal(V)_n,
  $
  where
  $
    cal(V)_n=-integral_0^tau E_(tau-r)
    (f(t_(n-1)+r)-f(t_(n-1)))dif r.
  $ <v3-t-variation-defect>
  Write $f_k=f(t_k)$. Abel summation gives the exact identity
  $
    sum_(k=1)^n E^(n-k)Q_a f_(k-1)
    =K_n f_0+sum_(k=1)^(n-1)K_(n-k)(f_k-f_(k-1)).
  $ <v3-t-abel>
  The bounded variation of $f$ and @v3-t-kernel-bound control this term by $C_omega tau^(1-omega)$ after applying $L^omega$.

  Combine the variation integrals before estimating them:
  $
    sum_(k=1)^n E^(n-k)cal(V)_k
    =-sum_(k=1)^n integral_(t_(k-1))^(t_k)
    E_(t_n-t)(f(t)-f(t_(k-1)))dif t.
  $
  Replace the force difference by the integral of $f'$ and exchange the order of integration. For each fixed derivative time in one step, the remaining integral of $(t_n-t)^(-omega)$ is at most
  $ tau^(1-omega)/(1-omega). $
  Therefore
  $
    norm(L^omega sum_(k=1)^n E^(n-k)cal(V)_k)
    <=C_omega tau^(1-omega)integral_0^T norm(f'(t))dif t.
  $
  Taking $omega=0$ and $omega=beta$ proves the two bounds. The cancellation in @v3-t-a-multiplier is what permits a first-order accumulated $L^2$ defect without a first-order semigroup increment bound for each unsmoothed force value.
]

== Consistency at the LRIb semigroup stage

Let
$
  g_(n-1)=cal(B)(E U_(n-1),E U_(n-1)),
  quad U_n=E U_(n-1)-tau g_(n-1)+R_(b,n).
$ <v3-t-b-defect>
The two defect definitions imply
$
  R_(b,n)=R_(a,n)+tau(g_(n-1)-E f_(n-1)).
$ <v3-t-defect-relation>
For LRIb we will propagate the stages $E v^n$. Its relevant accumulated defect is therefore
$
  chi_(b,n)=sum_(k=1)^n E^(n-k+1)R_(b,k).
$ <v3-t-b-accumulated>

#statement[Lemma (accumulated defects for the LRIb stages $E v^n$)][
  Under @v3-t-reference-bounds,
  $
    max_n norm(chi_(b,n))<=C tau,
    quad max_n norm(chi_(b,n))_X<=C_beta tau^(1-beta).
  $ <v3-t-b-accumulated-bound>
  The nodal one-step defect also satisfies the elementary bound
  $ norm(R_(b,n))<=C tau. $ <v3-t-b-raw-local>
]
#proof[
  From @v3-t-defect-relation,
  $
    chi_(b,n) & =E chi_(a,n)
                +tau sum_(k=1)^n E^(n-k+1)(I-E)f_(k-1) \
              & quad +tau sum_(k=1)^n E^(n-k+1)(g_(k-1)-f_(k-1)).
  $ <v3-t-b-split>
  The partial sums of the middle kernel are exactly $tau E(I-E^m)$. Their operator norms from $H$ to $H$ and from $H$ to $X$ are bounded by $C tau$ and $C_beta tau^(1-beta)$, respectively. Abel summation and the force variation bound apply as before.

  For the last sum, put $delta=(E-I)U$. The uniform graph bound gives
  $
    norm(delta)<=C tau, quad norm(delta)_(H^1)<=C tau^(1/2).
  $ <v3-t-reference-filter-increment>
  Both $U$ and $E U$ have uniform graph norms and hence uniform $L^infinity$ norms. Integration by parts yields
  $
    norm(cal(B)(E U,E U)-cal(B)(U,U))_(-1)
    <=C norm(delta)<=C tau.
  $ <v3-t-b-filter-negative>
  The continuous or discrete trilinear estimate with the other factor in a bounded graph-norm set gives, independently,
  $
    norm(cal(B)(E U,E U)-cal(B)(U,U))
    <=C norm(delta)_(H^1)<=C tau^(1/2).
  $ <v3-t-b-filter-strong>
  Apply the second smoothing estimate in @v3-t-smoothing to @v3-t-b-filter-negative. Since
  $ tau sum_(m=1)^n (m tau)^(-1/2)<=C_T, $
  the last sum in @v3-t-b-split is $O(tau)$ in $H$. Apply the first smoothing estimate to @v3-t-b-filter-strong to bound it in $X$ by $C tau^(1/2)$, which is at most $C tau^(1-beta)$ for $tau<=1$ and $beta>1/2$. The lag is always at least one time step, so no unsmoothed final term occurs in this stage estimate. The first term in @v3-t-b-split is covered by @v3-t-a-accumulated-bound.

  Finally, the mild equation gives $norm(U_n-E U_(n-1))<=C tau$, and $norm(g_(n-1))<=C$. These facts prove @v3-t-b-raw-local. This local $O(tau)$ bound will be used only to recover the nodal velocity from the semigroup stage; it is not summed over time steps.
]

== Scalar consistency

Set $s_n=exp(-t_n/T)$ and define
$
  f_(a,n)^ast=E f_(n-1), quad f_(b,n)^ast=g_(n-1),
$ <v3-t-exact-forces>
$
  (s_n-s_(n-1))/tau
  =-s_n/T+s_n^(-1)(f_(j,n)^ast,U_n)+epsilon_(j,n),
  quad j in {a,b}.
$ <v3-t-scalar-defect>

#statement[Lemma (scalar defect without nonlinear trace compatibility)][
  For both variants,
  $ abs(epsilon_(j,n))<=C tau. $ <v3-t-scalar-defect-bound>
]
#proof[
  The backward difference defect of $s(t)=exp(-t/T)$ is $O(tau)$. For LRIa, skew symmetry gives $(f_(n-1),U_(n-1))=0$, and self-adjointness gives
  $
    (E f_(n-1),U_n)=(f_(n-1),E U_n-U_(n-1)).
  $
  The second factor has norm at most
  $ norm(U_n-U_(n-1))+norm((E-I)U_(n-1))<=C tau $
  by @v3-t-reference-bounds. For LRIb, $(g_(n-1),E U_(n-1))=0$, whereas $norm(g_(n-1))<=C$ and $norm(U_n-E U_(n-1))<=C tau$. Thus both scalar pairings are $O(tau)$. Use $s_n^(-1)<=exp(1)$ to conclude.
]

== One common numerical stage equation

Define numerical and reference stages by
$
      Y_n=v^n, quad V_n=U_n && "for LRIa-SAV", \
  Y_n=E v^n, quad V_n=E U_n && "for LRIb-SAV".
$ <v3-t-stage-definitions>
Applying $E$ to the nodal LRIb velocity update shows that both numerical stage sequences satisfy the same equation:
$
  Y_n=E Y_(n-1)-tau(S^n/s_n)E cal(B)(Y_(n-1),Y_(n-1)).
$ <v3-t-common-stage>
The reference one-step defect is $R_(a,n)$ for LRIa and $E R_(b,n)$ for LRIb, so the accumulated defects are exactly those already estimated.

Initialize the numerical velocity with the reference initial value and take $S^0=1$. Put
$
  x_n=Y_n-V_n, quad eta_n=S^n-s_n,
  quad e_n=v^n-U_n,
$ <v3-t-stage-errors>
$
  delta cal(B)_(n-1)
  =cal(B)(Y_(n-1),Y_(n-1))-cal(B)(V_(n-1),V_(n-1)).
$ <v3-t-nonlinear-difference>
Then $x_0=0$, $eta_0=0$, and the exact mild error equation is
$
  x_n=-tau sum_(k=1)^n E^(n-k+1)
  (delta cal(B)_(k-1)+(eta_k/s_k)cal(B)(Y_(k-1),Y_(k-1)))
  -chi_(j,n).
$ <v3-t-mild-stage-error>
For LRIa, $e_n=x_n$. For LRIb, subtraction of the nodal updates gives the separate identity
$
  e_n=x_(n-1)-tau delta cal(B)_(n-1)
  -tau(eta_n/s_n)cal(B)(Y_(n-1),Y_(n-1))-R_(b,n).
$ <v3-t-raw-recovery>
The nodal velocity is recovered using this identity, never by applying the unbounded inverse of $E$.

== Scalar error estimates under a provisional stage bound

Temporarily suppose that $norm(x_k)_X<=1$ at the preceding stages. The fractional embedding and the reference bounds imply
$
  norm(Y_k)_(L^infinity)+norm(Y_k)_(H^1)<=C,
  quad norm(cal(B)(Y_k,Y_k))<=C,
$ <v3-t-stage-provisional>
$
  norm(delta cal(B)_k)<=C norm(x_k)_X.
$ <v3-t-X-lipschitz>
The actual forces in the nodal updates are $f_(a,n)=E cal(B)(Y_(n-1),Y_(n-1))$ and $f_(b,n)=cal(B)(Y_(n-1),Y_(n-1))$. Consequently $norm(f_(j,n))<=C$. Set $F_(j,n)=f_(j,n)-f_(j,n)^ast$. The exact scalar error equation is
$
  eta_n-eta_(n-1)
  =-tau/T eta_n+tau/s_n ((f_(j,n),e_n)+(F_(j,n),U_n))
  -tau epsilon_(j,n).
$ <v3-t-scalar-error>

The second pairing admits an $L^2$ estimate even in this provisional stage. For LRIa move $E$ onto $U_n$; for LRIb use $U_n$ directly. In either case the pairing has the form $(delta cal(B),Phi)$, with $Phi=E U_n$ or $Phi=U_n$. Writing $x=Y-V$, exact divergence freedom gives
$
  (delta cal(B),Phi)
  =b(x,Y,Phi)+b(V,x,Phi)
  =-b(x,Phi,Y)-b(V,Phi,x).
$ <v3-t-scalar-pairing>
Hence
$
  abs((F_(j,n),U_n))
  <=(norm(Y_(n-1))_(L^infinity)+norm(V_(n-1))_(L^infinity))
  norm(nabla Phi)norm(x_(n-1))
  <=C norm(x_(n-1)).
$ <v3-t-scalar-L2-lipschitz>
Only a first derivative in $L^2$ is required of the reference test function. Combining this estimate with scalar consistency gives
$
  abs((1+tau/T)eta_n-eta_(n-1))
  <=C tau(norm(e_n)+norm(x_(n-1)))+C tau^2.
$ <v3-t-scalar-recurrence>
For LRIb, @v3-t-raw-recovery also gives
$
  norm(e_n)<=norm(x_(n-1))+C tau norm(x_(n-1))_X
  +C tau abs(eta_n)+C tau.
$ <v3-t-raw-coarse-bound>
These estimates do not assume a bound on the nodal LRIb velocity in $H^1$ or $L^infinity$.

== First pass: proving the stage bound

#statement[Lemma (mesh-independent fractional stage estimate)][
  There exists $tau_0>0$, independent of the spatial mesh, such that for both schemes and $0<tau<=tau_0$,
  $
    max_n (norm(x_n)_X+abs(eta_n))<=C tau^(1-beta).
  $ <v3-t-coarse-stage-estimate>
]
#proof[
  Work up to a possible first stage at which $norm(x_n)_X>1$. All preceding stages satisfy the provisional estimates. Apply $L^beta$ to @v3-t-mild-stage-error and use the accumulated-defect bounds:
  $
    norm(x_n)_X<=C tau^gamma
    +C tau sum_(k=1)^n ((n-k+1)tau)^(-beta)
    (norm(x_(k-1))_X+abs(eta_k)).
  $ <v3-t-coarse-velocity>
  For LRIa use $e_n=x_n$ in @v3-t-scalar-recurrence. For LRIb use @v3-t-raw-coarse-bound. Summing the resulting scalar recurrence, and absorbing its current scalar term for sufficiently small $tau$, gives
  $
    abs(eta_n)<=C tau
    +C tau sum_(k=0)^n (norm(x_k)_X+abs(eta_k)).
  $ <v3-t-coarse-scalar>
  Let $Z_n=norm(x_n)_X+abs(eta_n)$. The current-index terms in @v3-t-coarse-velocity and @v3-t-coarse-scalar are at most
  $ C(tau^(1-beta)+tau)Z_n. $
  They can be absorbed by choosing a time threshold independent of $h$. Reindexing the remaining terms and using the fact that $t^(-beta)$ dominates a positive constant on $(0,T]$ gives
  $
    Z_n<=C tau^gamma
    +C tau sum_(k=0)^(n-1)((n-k)tau)^(-beta)Z_k.
  $ <v3-t-coarse-volterra>

  For clarity, the discrete weakly singular Gronwall estimate used here has constants independent of the mesh and the number of steps. Choose $d>0$ such that $C(2d)^(1-beta)/(1-beta)<=1/2$, and restrict the mesh-independent threshold so that $tau<=d$. Group the grid points into blocks of $ceil(d/tau)$ steps; each full block has length between $d$ and $2d$. The elementary estimate
  $ tau sum_(ell=1)^m (ell tau)^(-beta)<=(m tau)^(1-beta)/(1-beta) $
  absorbs the contribution from the current time block. Contributions from earlier blocks are bounded inductively. At most $ceil(T/d)+1$ blocks are needed, proving $max_n Z_n<=C_T tau^gamma$.

  Finally choose $tau_0$ smaller, if necessary, so that $C_T tau_0^gamma<=1/2$. The estimate contradicts a first exit from the unit stage ball and therefore holds at every step. Thus the uniform stage $L^infinity$ and $H^1$ bounds have now been proved, rather than assumed. For LRIb the bounded stage is $E v^n$; this argument asserts no such uniform bound for its raw nodal velocity.
]

== Second pass: first-order error in the physical norm

#statement[Theorem (unconditional first-order temporal convergence of both SAV variants)][
  With the reference bounds derived from $u_0 in D(A)$ and the stated spatial hypotheses, both LRIa-SAV and LRIb-SAV satisfy
  $
    max_(0<=n<=N)(norm(v^n-U_n)+abs(S^n-s_n))<=C tau.
  $ <v3-t-main-theorem>
  In the Galerkin realization, the constant is independent of $h$ and there is no relation between $tau$ and $h$. The normalized auxiliary coefficient satisfies the same temporal order.
]
#proof[
  First suppose $tau<=tau_0$. The stage bound is now available. The same integration by parts as in @v3-t-scalar-pairing, with an arbitrary energy-space test function, proves
  $
    norm(delta cal(B)_k)_(-1)
    <=C(norm(Y_k)_(L^infinity)+norm(V_k)_(L^infinity))norm(x_k)
    <=C norm(x_k).
  $ <v3-t-refined-lipschitz>
  Apply the $H_(-1)$-to-$H$ semigroup estimate to @v3-t-mild-stage-error. The force multiplying $eta_k$ is already bounded in $H$, and the accumulated velocity defect is $O(tau)$ in $H$. Therefore
  $
    norm(x_n)<=C tau
    +C tau sum_(k=1)^n ((n-k+1)tau)^(-1/2)norm(x_(k-1))
    +C tau sum_(k=1)^n abs(eta_k).
  $ <v3-t-refined-velocity>
  For LRIb, the coarse stage estimate in @v3-t-raw-coarse-bound gives
  $
    norm(e_n)<=norm(x_(n-1))+C tau(1+abs(eta_n)).
  $ <v3-t-refined-raw>
  For LRIa, $norm(e_n)=norm(x_n)$. Substituting these relations into @v3-t-scalar-recurrence yields the refined scalar estimate
  $
    abs(eta_n)<=C tau
    +C tau sum_(k=0)^n (norm(x_k)+abs(eta_k)).
  $ <v3-t-refined-scalar>
  Combine @v3-t-refined-velocity and @v3-t-refined-scalar, absorb the current terms for sufficiently small $tau$, and apply the same weakly singular Gronwall argument with exponent $1/2$. This proves
  $
    max_n (norm(x_n)+abs(eta_n))<=C tau.
  $ <v3-t-refined-stage>
  For LRIa this is the nodal velocity estimate. For LRIb, @v3-t-refined-raw recovers the same estimate for $v^n-U_n$. Since $s_n>=exp(-1)$, it also gives
  $ max_n abs(S^n/s_n-1)<=C tau. $ <v3-t-coefficient-error>

  To extend the displayed estimate to larger steps $tau_0<=tau<=T$, use the unconditional modified-energy bound and the bounded reference trajectory. They give a uniform bound $M_0$ on $norm(v^n-U_n)+abs(S^n-s_n)$. Hence this quantity is at most $(M_0/tau_0)tau$ on that remaining range. Enlarging the constant proves @v3-t-main-theorem for every admissible uniform time step, still without a mesh-ratio condition. The proof of the small-step rate, where accuracy is meaningful, was obtained independently of this final extension.
]

The theorem is a nodal $L^2$ velocity and SAV estimate. Its proof uses cancellation of accumulated defects and a fractional-norm bound for the appropriate stages. The projected convection may have nonzero tangential trace.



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
  These bounds hold for $tau=T/N$ without coupling $tau$ to $h$. Their constants may depend on the fixed positive viscosity and the stated data, but not on $h$, $tau$, or $N$.
]
#proof[
  The temporal theorem in the preceding section gives
  $max_n (norm(v_h^n-U_h (t_n))+abs(S_h^n-s_n))<=C tau$.
  Apply the spatial estimate @v3-sp-spatial-error and the triangle inequality @v3-sp-error-transfer. The scalar reference is exactly $s(t)$ for every spatial mesh, so it contributes no spatial error. Finally $s_n^(-1)<=exp(1)$ proves @v3-final-coefficient. The temporal proof initially uses a threshold $tau_0$ depending only on the data. For $tau>=tau_0$, unconditional numerical energy stability and the exact velocity energy bound give an error bounded by a data-dependent constant, which is at most $C tau/tau_0$. Enlarging $C$ covers this remaining range. Thus no mesh-dependent threshold, hidden or explicit, is needed.
]

The only high norm controlled for the numerical method is the fractional norm of its nonlinear evaluation stages, and that bound was proved by induction. In particular, a uniform graph or $H^1$ bound for nodal LRIb nodes is not an input.

== Valid gradient and dissipation conclusions

Write $e_h^n=v_h^n-U_h (t_n)$ and $w_{h,n}=E_h (tau)v_h^(n-1)$. Gradient statements refer to the ordinary conforming gradient, with viscosity absorbed into the constants below.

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
  Spectral calculus gives
  $
    norm(A_h^(1/2)E_h (tau)e_h^(n-1))
    <=C tau^(-1/2)norm(e_h^(n-1))<=C tau^(1/2).
  $ <v3-grad-error-smoothing>
  The semidiscrete mild formula and @v3-sp-force-bv imply
  $
    norm(A_h^(1/2)(E_h (tau)U_h (t_(n-1))-U_h (t_n)))
    <=C integral_0^tau (tau-r)^(-1/2)dif r<=C tau^(1/2).
  $ <v3-grad-reference-step>
  Add the two estimates and the spatial $H^1$ estimate in @v3-sp-spatial-error to obtain @v3-grad-stage.

  For LRIa, the difference between the new node and the preceding semigroup stage is
  $v_h^n-w_(h,n)=-tau(S_h^n/s_n)E_h (tau)B_h (v_h^(n-1),v_h^(n-1))$.
  The fractional-stage argument has proved a uniform $L^2$ bound for the displayed convection term before the outer semigroup, for $tau<=tau_0$. Therefore
  $
    norm(A_h^(1/2)(v_h^n-w_(h,n)))<=C tau^(1/2),
  $
  proving @v3-grad-a. Summation with weight $tau$ gives the accumulated bounds.
]

The threshold in this proposition is independent of the spatial mesh; it introduces no step-to-mesh condition. For LRIb, @v3-grad-stage applies to $w_(h,n)$. Appendix A treats $v_h^n$.

The temporal nodal theorem also gives useful, safe bounds on the full error dissipation. Put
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
Summing the nodal $O(tau^2)$ bounds over $N=T/tau$ steps proves the second line. In the scalar error equation, the nodal errors, the nonlinear reference pairing, and the scalar defect are all $O(tau)$; hence $abs(eta_n-eta_(n-1))<=C tau^2$, which proves the third line. These estimates keep the distinction between first-order nodal convergence and a stronger energy-norm assertion that the present boundary setting does not justify.

== Time discretization with continuous space

#statement[Corollary (continuous-space Dirichlet velocity estimate)][
  On a two-dimensional domain satisfying @v3-stokes-h2, let $u_0 in D(A)$ and initialize the continuous-space schemes by $v^0=u_0$, $S^0=1$. Then, for each of the two schemes,
  $
    max_(0<=n<=N)(norm(v^n-u(t_n))+abs(S^n-s_n))<=C tau.
  $ <v3-continuum-error>
  No nonlinear zero-trace compatibility or $H^3$ Stokes estimate is required. LRIa nodes are in $V$; LRIb is interpreted as an $H$-valued time update with $V$-valued stages $E_tau v^n$.
]
#proof[
  Use $L=A$, $cal(B)=B$, and $U=u$ in the temporal analysis. The continuous two-dimensional Agmon and gradient-$L^4$ inequalities replace @v3-sp-discrete-sobolev. The differentiated Navier–Stokes energy argument is the same as @v3-sp-differentiated-energy: for $u_0 in D(A)$ it gives $u_t in L^infinity (0,T;H) inter L^2 (0,T;V)$, a uniform $A$-graph bound for $u$, and $B(u,u) in H^1 (0,T;H)$. These estimates are justified first for Galerkin approximations and then by passage to the strong solution; the uniform bounds just proved supply the passage. Thus all reference bounds needed for the spectral, scalar, and fractional-stage arguments follow from the equation. The dyadic proof of the fractional embedding uses only the ordinary $H^2$ graph estimate. Every subsequent estimate is unchanged, proving @v3-continuum-error.
]

The corollary estimates the approximation to the no-slip PDE in $L^2$. It does not turn the unmodified LRIb endpoint formula into a full zero-trace continuous-space method. Appendix A gives a precise reason why that stronger assertion would be false.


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
The streamfunction space is the fitted tensor-product Bogner–Fox–Schmit construction.#cite(5) Since $Psi_h subset H_0^2 (Omega)$, the velocity space satisfies
$
  V_h subset H_0^1 (Omega)^2, quad nabla dot v_h=0
  quad (v_h in V_h).
$ <num-conformity>
Both components of every numerical velocity therefore vanish on every boundary edge. The velocity dimension is $4(m-1)^2$. This is a mesh-refined conforming finite element computation; it is neither a fixed-dimensional modal test nor a Scott–Vogelius implementation. The local velocity components lie in $Q_(3,2)$ and $Q_(2,3)$, respectively. The cubic-Hermite interpolation estimate gives velocity approximation orders $h^3$ in $L^2$ and $h^2$ in $H^1$ for sufficiently regular streamfunctions. These higher approximation orders describe this test family; the general fully discrete theorem in this paper retains the spatial order $h^2$ in @v3-sp-spatial-error. The full Fortin theory for this streamfunction construction is not asserted here: the experiment checks the algorithms and their energy identity independently of that additional family-specific analysis.

To assemble the velocity mass and stiffness matrices, let $M_0,M_1,M_2$ be the one-dimensional Gram matrices of the Hermite basis and its first and second derivatives. Tensor assembly gives
$
  M & =M_1 ⊗ M_0+M_0 ⊗ M_1, \
  K & =nu(M_2 ⊗ M_0+2M_1 ⊗ M_1+M_0 ⊗ M_2).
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
We set $nu=0.05$, $T=0.2$, and $S_h^0=1$. The scalar decay time equals $T$, so the exact auxiliary variable is $s_n=exp(-t_n/T)$. The initial projected nonlinear term is nonzero; on the $m=4$ mesh its $L^2$ norm is approximately $0.27984$.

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
The cross term in the numerator is retained for LRIa. For LRIb it vanishes by skew symmetry, up to roundoff. The Euclidean norm of $y$ is exactly the finite element velocity $L^2$ norm in these coordinates.

We integrate @num-reference-ode with a fourth-order integrating-factor Runge–Kutta method. The temporal comparison uses the same spatial mesh as the SAV run; the spatial comparison uses a finer mesh. In each case we halve the reference time step until consecutive reference solutions agree within $2 times 10^(-10)$ in the maximum sampled $L^2$ norm. These are comparisons with semidiscrete solutions. Appendix B gives the commands that reproduce the tables.

== Temporal refinement for both SAV schemes

Fix $m=4$, giving 36 velocity degrees of freedom, and take $N=16,32,dots,512$ equal time steps. Let $u_h^"ref"$ denote the high-accuracy same-mesh reference velocity. Define
$
  E_0 (N) & =max_(0<=n<=N)norm(v_h^n-u_h^"ref" (t_n)), \
  E_1 (N) & =max_(0<=n<=N)norm(nabla(v_h^n-u_h^"ref" (t_n))), \
  E_S (N) & =max_(0<=n<=N)abs(S_h^n-s_n).
$ <num-temporal-errors>
Each reported rate is $log_2 (E(N)/E(2N))$. The scalar reference is evaluated analytically. For the velocity reference, increasing the number of reference steps from 512 to 1024 changes the solution by less than $4.90 times 10^(-14)$ at the 513 sampled times, which include all time nodes used in these tests.

#figure(
  {
    set text(size: 9pt)
    show math.equation: set text(size: 9pt)
    table(
      columns: (0.45fr, 1.5fr, 0.65fr, 1.5fr, 0.65fr, 1.5fr, 0.65fr),
      align: (right, right, right, right, right, right, right),
      inset: (x: 3pt, y: 5pt),
      stroke: none,
      table.hline(stroke: 0.8pt),
      table.header([$N$], [$E_0 (N)$], [Rate], [$E_1 (N)$], [Rate], [$E_S (N)$], [Rate]),
      table.hline(stroke: 0.45pt),
      [16], [$6.77755 times 10^(-4)$], [—], [$1.63345 times 10^(-2)$], [—], [$1.12153 times 10^(-2)$], [—],
      [32],
      [$3.46854 times 10^(-4)$],
      [0.9664],
      [$8.41953 times 10^(-3)$],
      [0.9561],
      [$5.68034 times 10^(-3)$],
      [0.9814],
      [64],
      [$1.75202 times 10^(-4)$],
      [0.9853],
      [$4.26871 times 10^(-3)$],
      [0.9799],
      [$2.85880 times 10^(-3)$],
      [0.9906],
      [128],
      [$8.80485 times 10^(-5)$],
      [0.9926],
      [$2.14929 times 10^(-3)$],
      [0.9899],
      [$1.43412 times 10^(-3)$],
      [0.9952],
      [256],
      [$4.41366 times 10^(-5)$],
      [0.9963],
      [$1.07830 times 10^(-3)$],
      [0.9951],
      [$7.18246 times 10^(-4)$],
      [0.9976],
      [512],
      [$2.20967 times 10^(-5)$],
      [0.9981],
      [$5.40068 times 10^(-4)$],
      [0.9975],
      [$3.59421 times 10^(-4)$],
      [0.9988],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [LRIa-SAV: maximum nodal temporal errors on the fixed Dirichlet finite element mesh.],
) <num-temporal-lria>

#figure(
  {
    set text(size: 9pt)
    show math.equation: set text(size: 9pt)
    table(
      columns: (0.45fr, 1.5fr, 0.65fr, 1.5fr, 0.65fr, 1.5fr, 0.65fr),
      align: (right, right, right, right, right, right, right),
      inset: (x: 3pt, y: 5pt),
      stroke: none,
      table.hline(stroke: 0.8pt),
      table.header([$N$], [$E_0 (N)$], [Rate], [$E_1 (N)$], [Rate], [$E_S (N)$], [Rate]),
      table.hline(stroke: 0.45pt),
      [16], [$9.09358 times 10^(-4)$], [—], [$2.12283 times 10^(-2)$], [—], [$1.11574 times 10^(-2)$], [—],
      [32],
      [$4.45355 times 10^(-4)$],
      [1.0299],
      [$1.03609 times 10^(-2)$],
      [1.0348],
      [$5.64972 times 10^(-3)$],
      [0.9818],
      [64],
      [$2.20370 times 10^(-4)$],
      [1.0150],
      [$5.10999 times 10^(-3)$],
      [1.0197],
      [$2.84303 times 10^(-3)$],
      [0.9908],
      [128],
      [$1.09596 times 10^(-4)$],
      [1.0077],
      [$2.53737 times 10^(-3)$],
      [1.0100],
      [$1.42611 times 10^(-3)$],
      [0.9953],
      [256],
      [$5.46498 times 10^(-5)$],
      [1.0039],
      [$1.26428 times 10^(-3)$],
      [1.0050],
      [$7.14210 times 10^(-4)$],
      [0.9977],
      [512],
      [$2.72878 times 10^(-5)$],
      [1.0020],
      [$6.31045 times 10^(-4)$],
      [1.0025],
      [$3.57395 times 10^(-4)$],
      [0.9988],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [LRIb-SAV: maximum nodal temporal errors on the fixed Dirichlet finite element mesh.],
) <num-temporal-lrib>

Both schemes exhibit first-order temporal convergence in the nodal velocity, gradient, and scalar errors. On the final refinement, the observed $L^2$ velocity rates are $0.9981$ for LRIa and $1.0020$ for LRIb; the corresponding gradient rates are $0.9975$ and $1.0025$. These are fixed-mesh observations for the actual unforced Dirichlet discretizations. They do not establish a mesh-uniform temporal estimate by themselves.

== Spatial refinement and separation of the time error

The spatial comparison solution is the high-accuracy semidiscrete finite element velocity on $m=32$ cells per coordinate, with 3844 velocity degrees of freedom. At the final time, define
$
  D_0 (m) & =norm(v_h^N-u_(1/32)^"ref" (T)), \
  D_1 (m) & =norm(nabla(v_h^N-u_(1/32)^"ref" (T))).
$ <num-spatial-errors>
These quantities are differences from a finer finite element reference, not exact PDE errors. We use $m=2,4,8,16$ and $N=32m^2$, so
$
  tau=(T/32)h^2.
$ <num-space-time-path>
The number of time steps is therefore $128,512,2048,8192$, respectively. A separate high-accuracy semidiscrete solution on each tested mesh measures the temporal contamination of every reported spatial difference.

#figure(
  {
    set text(size: 9.2pt)
    show math.equation: set text(size: 9.2pt)
    table(
      columns: (0.8fr, 0.45fr, 1.6fr, 0.7fr, 1.6fr, 0.7fr),
      align: (left, right, right, right, right, right),
      inset: (x: 4pt, y: 5pt),
      stroke: none,
      table.hline(stroke: 0.8pt),
      table.header([Scheme], [$m$], [$D_0 (m)$], [Rate], [$D_1 (m)$], [Rate]),
      table.hline(stroke: 0.45pt),
      [LRIa], [2], [$2.87357 times 10^(-2)$], [—], [$4.26243 times 10^(-1)$], [—],
      [LRIa], [4], [$6.95925 times 10^(-3)$], [2.0458], [$1.90014 times 10^(-1)$], [1.1656],
      [LRIa], [8], [$1.03142 times 10^(-3)$], [2.7543], [$5.39269 times 10^(-2)$], [1.8170],
      [LRIa], [16], [$1.32848 times 10^(-4)$], [2.9568], [$1.34795 times 10^(-2)$], [2.0002],
      table.hline(stroke: 0.35pt),
      [LRIb], [2], [$2.87356 times 10^(-2)$], [—], [$4.26244 times 10^(-1)$], [—],
      [LRIb], [4], [$6.95409 times 10^(-3)$], [2.0469], [$1.90033 times 10^(-1)$], [1.1654],
      [LRIb], [8], [$1.03113 times 10^(-3)$], [2.7536], [$5.39304 times 10^(-2)$], [1.8171],
      [LRIb], [16], [$1.32805 times 10^(-4)$], [2.9568], [$1.34797 times 10^(-2)$], [2.0003],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [Final-time spatial reference differences for both schemes. The comparison mesh has $m=32$; each tested mesh uses $N=32m^2$.],
) <num-spatial-table>

The last spatial refinement yields $L^2$ rates of $2.9568$ for both methods and gradient rates of $2.0002$ and $2.0003$. These observations approach the $h^3$ and $h^2$ approximation orders of the selected velocity space. Over the tested meshes, the separately measured same-mesh temporal contribution is less than $1.04%$ of $D_0$ and less than $0.22%$ of $D_1$. On the finest tested mesh, the $L^2$ temporal errors are $5.91 times 10^(-7)$ for LRIa and $1.37 times 10^(-6)$ for LRIb. Thus the reported spatial differences are dominated by spatial approximation on this range. Since @num-space-time-path has $tau$ proportional to $h^2$, this finite-range observation does not assert asymptotic cubic convergence along that path for arbitrarily small $h$.

The reference time integration is also checked independently. On the $m=32$ mesh, doubling the reference step count from 1024 to 2048 changes the final velocity by $2.38 times 10^(-11)$ in $L^2$. The adjacent semidiscrete mesh differences are
$
   norm(u_(1/8)^"ref" (T)-u_(1/16)^"ref" (T)) & =1.02202 times 10^(-3), \
  norm(u_(1/16)^"ref" (T)-u_(1/32)^"ref" (T)) & =1.32847 times 10^(-4).
$ <num-reference-refinement>
These comparisons document refinement of the numerical reference; they do not turn the fine-mesh solution into an exact PDE solution.

== Energy identity and interpretation

At every step, the implementation evaluates the full energy identity, not only energy monotonicity. In mass-orthonormal coordinates it is
$
  cal(H)_n & =norm(y^n)^2+abs(S_h^n)^2, \
         0 & =cal(H)_n-cal(H)_(n-1)
             +sum_j (1-exp(-2tau lambda_j))abs(y_j^(n-1))^2 \
           & quad +norm(y^n-w)^2+abs(S_h^n-S_h^(n-1))^2
             +(2tau/T)abs(S_h^n)^2.
$ <num-energy-identity>
Across both schemes and all temporal and spatial tests, the largest absolute one-step residual is below $7.0 times 10^(-16)$ in double precision. The largest energy increment in the spatial run is $-5.04 times 10^(-5)$. The boundary traces and divergence vanish by the conforming streamfunction construction and in their direct evaluations. For the projected initial velocity on the three independently refined meshes, the relative skew residual is below $3.07 times 10^(-16)$.

The finite element results compare the two SAV updates under temporal and spatial refinement and check their energy balances. The convergence proof requires no nonlinear zero-trace compatibility. The first-order gradient rates in the fixed-mesh tables do not contradict the obstruction proved in the appendix: they concern a fixed finite-dimensional space, whereas that obstruction concerns uniformity as the mesh is refined independently of the time step. The choice $tau$ proportional to $h^2$ in the spatial table isolates spatial error on the tested range; it is an experimental choice, not a hypothesis of the velocity error theorem. No pressure recovery, exact-reference claim, or viscosity-uniform conclusion is inferred.


== Independent time and mesh refinement

To examine time accuracy while varying the spatial mesh independently, we retain the same unforced Dirichlet problem and use $m=4,8,16$, with $N=16,32,64,128$ on each mesh. The three spaces have 36, 196, and 900 velocity degrees of freedom. Every temporal error is measured against a step-refined integrating-factor Runge–Kutta solution of the semidiscrete equation on its own mesh. Define the error divided by the time step as
$
  cal(C)_ell (m,N)=tau^(-1)max_(0<=n<=N)
  norm(v_(h,ell)^n-U_h^"ref" (t_n)), quad ell in {a,b}.
$ <v3-num-independent-scaled-error>
This division by $tau$ does not change the ordinary $L^2$ inner product used in the computation. The table also records $tau/h^2$, with $h=1/m$ and $T=0.2$.

#figure(
  {
    set text(size: 9.3pt)
    show math.equation: set text(size: 9.3pt)
    table(
      columns: (0.6fr, 0.7fr, 1.1fr, 1.4fr, 1.4fr),
      align: (right, right, right, right, right),
      inset: (x: 6pt, y: 4pt),
      stroke: none,
      table.hline(stroke: 0.8pt),
      table.header([$m$], [$N$], [$tau/h^2$], [$cal(C)_a (m,N)$], [$cal(C)_b (m,N)$]),
      table.hline(stroke: 0.45pt),
      [4], [16], [0.200], [0.0542204], [0.0727486],
      [4], [32], [0.100], [0.0554967], [0.0712569],
      [4], [64], [0.050], [0.0560646], [0.0705185],
      [4], [128], [0.025], [0.0563511], [0.0701414],
      table.hline(stroke: 0.3pt),
      [8], [16], [0.800], [0.0491384], [0.0731295],
      [8], [32], [0.400], [0.0502074], [0.0717250],
      [8], [64], [0.200], [0.0508819], [0.0710161],
      [8], [128], [0.100], [0.0512180], [0.0706644],
      table.hline(stroke: 0.3pt),
      [16], [16], [3.200], [0.0517601], [0.0764249],
      [16], [32], [1.600], [0.0536031], [0.0743589],
      [16], [64], [0.800], [0.0547013], [0.0732722],
      [16], [128], [0.400], [0.0553415], [0.0727228],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [Independent variation of the time step and Dirichlet finite element mesh. The columns show maximum nodal velocity errors divided by $tau$. This finite experiment does not prove the unconditional convergence theorem.],
) <v3-num-independent-table>

The ratio $tau/h^2$ ranges from $0.025$ to $3.2$. In particular, the finest mesh includes cases with $tau>h^2$. Over these tests, $cal(C)_a$ stays between $0.0491$ and $0.0564$, and $cal(C)_b$ between $0.0701$ and $0.0765$. The observed velocity orders from $N=64$ to $N=128$, listed in increasing mesh resolution, are $0.9926$, $0.9905$, and $0.9832$ for LRIa, and $1.0077$, $1.0072$, and $1.0109$ for LRIb. Thus the observed first-order errors do not develop a pronounced mesh dependence as the mesh-to-time ratio changes across this range.

Doubling the reference step count from 512 to 1024 changes the sampled velocities by less than $3.81 times 10^(-11)$ in $L^2$ on every tested mesh. All test nodes are sampled. The largest one-step energy-identity residual in this comparison is below $5.66 times 10^(-16)$. These results provide an independent-mesh numerical check of the proved estimate. They neither establish its uniform constants nor replace the analytical argument.


= Scope and hypotheses of the error estimates

The table records where each regularity and approximation property enters the estimates.

#figure(
  {
    set text(size: 9.3pt)
    show math.equation: set text(size: 9.3pt)
    table(
      columns: (1.25fr, 2.3fr),
      align: left,
      inset: (x: 5pt, y: 6pt),
      stroke: none,
      table.hline(stroke: 0.8pt),
      table.header([Condition or estimate], [Status in the proof]),
      table.hline(stroke: 0.4pt),
      [Two dimensions, fixed $nu>0$, Stokes $H^2$ regularity],
      [Used for Stokes reconstruction and the uniform graph estimates.],
      [$u_0 in H^2 inter V$],
      [Controls the initial Stokes graph norm and the initial Galerkin time derivative.],
      [Exact divergence freedom, quasiuniformity, base approximation, finite-$p$ Fortin stability],
      [Yield projection and discrete Sobolev estimates. The proof uses $p=2,4$.],
      [Uniform graph bound for $U_h$ and $U'_h in L^2 (0,T;V)$],
      [Derived from the Galerkin equation and differentiated energy; not assumed.],
      [$f_h in H^1 (0,T;H)$ and bounded total variation],
      [Derived from those graph and time-derivative bounds.],
      [Fractional regularity of numerical evaluation stages],
      [Proved by a first-exit argument and an integrable discrete convolution.],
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

The spatial approximation estimate gives $h^2$ in $L^2$ and $h$ in $H^1$. A higher-order finite element family may have better approximation properties, but such an extension is not asserted by replacing $2$ with an arbitrary polynomial order. Similarly, the two-dimensional graph estimates used here do not establish a three-dimensional global strong-solution theorem. A physical-pressure error estimate would require a specified recovery procedure.

The modified energy decays for every time step. The velocity and scalar converge at first order in time without a mesh condition. The gradient of $w_(h,n)=E_h(tau)v_h^(n-1)$ has rate $tau^(1/2)+h$, and LRIa has the same bound for its time nodes. For LRIb, the boundary obstruction in Appendix A shows that an unrestricted nodal gradient theorem would be false, even for a polynomial initial velocity on the square. This restriction concerns the observable being estimated; it is not a hidden condition in the $L^2$ convergence proof.

The mechanism that removes the unnecessary boundary compatibility is the bounded multiplier in @v3-t-a-multiplier, together with the force variation supplied by the equation. The mechanism that removes the mesh restriction is the fractional-stage bound @v3-t-coarse-stage-estimate, followed by the dual-norm estimate in the refined argument. The use of the actual Galerkin trajectory removes the artificial time derivative of the Stokes projection. These three steps preserve the original LRIa-SAV and LRIb-SAV updates while completing their mesh-independent nodal error analysis.


#pagebreak(weak: true)
#heading(numbering: none)[Appendix A. A boundary obstruction for the LRIb nodal gradient]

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
  We first give a general criterion. For $w in H^2 (Omega)^2 inter V$, put $f=(w dot nabla)w$. In two dimensions, $f in H^1 (Omega)^2$ and $f|_(partial Omega)=0$. Write $bb(P)f=f-nabla q$, with
  $
    Delta q=nabla dot f, quad partial_n q=0.
  $ <v3-ob-neumann>
  If $bb(P)f in V$, then $nabla q in H_0^1 (Omega)^2$. Consequently $q in H^2$, its tangential derivative vanishes on every edge, and continuity makes its boundary value a single constant. Green's formula with the harmonic polynomial $H(x,y)=x^2-y^2$ would give
  $
    integral_Omega (nabla dot f)H dif x
    =integral_Omega (Delta q)H dif x=0.
  $ <v3-ob-zero-moment>
  On the other hand, integration by parts and $nabla dot w=0$ give
  $
    integral_Omega (nabla dot f)H dif x
    =integral_Omega (w ⊗ w):nabla^2 H dif x
    =2(norm(w_1)^2-norm(w_2)^2).
  $ <v3-ob-moment>
  Thus a nonzero difference of the two component energies implies $bb(P)f in.not V$.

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
  Fix $tau$ and put $w_(h,tau)=E_h (tau)P_h u_0$. We first derive the required fixed-time convergence from the proved Ritz estimate. On the common space $H$, set $K_h=A_h^(-1)P_h$ and $K=A^(-1)$. The Ritz identity gives
  $
    norm(K_h-K)_(H arrow H)<=C h^2.
  $ <v3-ob-resolvent>
  Both operators are bounded, self-adjoint, and nonnegative. The functions
  $phi_tau (mu)=exp(-tau/mu)$ and $psi_tau (mu)=mu^(-1)exp(-tau/mu)$ for $mu>0$, extended by zero at $mu=0$, are continuous on their common bounded spectral interval. Polynomial approximation and continuous spectral calculus therefore yield
  $
    w_(h,tau) arrow w_tau, quad
    g_h:=A_h w_(h,tau) arrow A w_tau
    quad "in" H.
  $ <v3-ob-spectral-limit>
  Reconstruct $z_h=A^(-1)g_h$. Then $R_h z_h=w_(h,tau)$, $z_h arrow w_tau$ in $H^2$, and the Ritz estimate gives $norm(w_(h,tau)-z_h)_(H^1)<=C h norm(g_h)$. Hence $w_(h,tau) arrow w_tau$ in $H^1$. Discrete Agmon also bounds $norm(w_(h,tau))_infinity$ independently of $h$. Since $nabla w_tau in L^4$,
  $
    & norm(
        (w_(h,tau) dot nabla)w_(h,tau)
        -(w_tau dot nabla)w_tau
      ) \
    & quad <= norm(w_(h,tau))_infinity
      norm(nabla(w_(h,tau)-w_tau))
      +norm(w_(h,tau)-w_tau)_(L^4)norm(nabla w_tau)_(L^4)
      arrow 0.
  $ <v3-ob-fe-convection>
  Strong convergence of the orthogonal projections implies
  $B_h (w_(h,tau),w_(h,tau)) arrow f_tau$ in $L^2$. The scalar formula and the velocity update then prove the first assertion of @v3-ob-fe-limit.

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


#heading(numbering: none)[Appendix B. Implementation and reproducibility]

In a finite element basis, let $M$ be the mass matrix and $K_0$ the stiffness matrix without viscosity, so that $K=nu K_0$ in @num-matrices. The discrete generator is $M^(-1)K$. If $c(v)$ is the assembled convection load, its coefficient vector as an element of $V_h$ is $M^(-1)c(v)$. Consequently,
$
  E_h (tau)=exp(-tau M^(-1)K), quad
  norm(v_h)^2=v^("T")M v, quad (f_h,w_h)=f^("T")M w.
$ <impl-matrices>
The generalized eigenproblem $K Q=M Q Lambda$, $Q^("T")M Q=I$, gives a mass-orthonormal basis. Keeping all columns of $Q$ diagonalizes the semigroup on the full velocity space.

*Julia experiments.* From the directory containing this article, run
```sh
cd DirichletLRISAV
julia --project=. experiments.jl --all
julia --project=. verify_results.jl
```
The standalone package exports the mesh, velocity projection, and both SAV time steppers. The experiments record the temporal and spatial refinement results in CSV files. Final velocities on different meshes are compared on a common quadrature grid with an $m=32$ reference. The verification program checks the numerical results in those files.

The Julia reference solves @num-reference-ode by fourth-order integrating-factor Runge–Kutta. Step doubling continues until successive references differ by at most $2 times 10^(-10)$ in the sampled $L^2$ norm. The last temporal orders are $0.9981$ (LRIa) and $1.0020$ (LRIb). The last spatial $L^2$ order is $2.9568$ for both. The largest absolute energy-balance residual in the spatial run is $6.98 times 10^(-16)$.

*Formal verification.* From the directory containing this article, build the Lean 4 project with its pinned Mathlib release:
```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```
The main theorem in `LRISAV/PaperTheorem.lean` combines the spatial and temporal estimates on the same Galerkin solution. Its velocity and scalar error constants are fixed before the mesh and time grid are chosen. The proof uses the Stokes domain and Fortin hypotheses stated in the text. Separate modules treat the gradient estimates, the polynomial boundary obstruction, and the finite element matrix identities. The audit checks every imported project declaration for additional axioms.

#heading(numbering: none)[References]
#set text(size: 9.4pt)
#set par(first-line-indent: 0pt, leading: 0.45em)

[1] Li, B., Ma, S., and Schratz, K. A semi-implicit exponential low-regularity integrator for the Navier–Stokes equations. *SIAM Journal on Numerical Analysis*, 60(4), 2273–2292, 2022. #link("https://doi.org/10.1137/21M1437007")[doi:10.1137/21M1437007].

[2] Shen, J., Xu, J., and Yang, J. The scalar auxiliary variable (SAV) approach for gradient flows. *Journal of Computational Physics*, 353, 407–416, 2018. #link("https://doi.org/10.1016/j.jcp.2017.10.021")[doi:10.1016/j.jcp.2017.10.021].

[3] Guzmán, J., and Neilan, M. Inf-sup stable finite elements on barycentric refinements producing divergence-free approximations in arbitrary dimensions. *SIAM Journal on Numerical Analysis*, 56(5), 2826–2844, 2018. #link("https://doi.org/10.1137/17M1153467")[doi:10.1137/17M1153467].

[4] Heywood, J. G., and Rannacher, R. Finite element approximation of the nonstationary Navier–Stokes problem. I. Regularity of solutions and second-order error estimates for spatial discretization. *SIAM Journal on Numerical Analysis*, 19(2), 275–311, 1982. #link("https://doi.org/10.1137/0719018")[doi:10.1137/0719018].

[5] Burman, E., Hansbo, P., and Larson, M. G. Cut Bogner-Fox-Schmit elements for plates. *Advanced Modeling and Simulation in Engineering Sciences*, 7, article 27, 2020. #link("https://doi.org/10.1186/s40323-020-00164-3")[doi:10.1186/s40323-020-00164-3].

[6] Hairer, M. *An Introduction to Stochastic PDEs.* Theorem 4.25, Eq. (4.6). #link("https://www.hairer.org/SPDEs.pdf")[Author’s lecture notes].
