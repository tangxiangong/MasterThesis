// Self-contained Typst manuscript. No external packages or bibliography files.
// Compile: typst compile nonsmooth_cn_sav.typ nonsmooth_cn_sav.pdf
// Tested with the Typst 0.15.2 Python package; no LaTeX installation is needed.
// Math: separate scripts from following domain parentheses, e.g. L^infinity (Omega)^2.
// Quotient spaces use 'slash'; '/' is reserved for mathematical fractions.
// Separate a divergence dot from parentheses: 'dot (...)', not the accent 'dot(...)'.
// Fill the optional author metadata and the numerical result cells after running
// the experiments. All numerical entries and plot panels are intentionally blank.
#let paper-title = [A conditional second-order analysis of a graded Crank–Nicolson SAV finite element method for the Navier–Stokes equations with nonsmooth initial data]
#let authors = ()
#let affiliations = ()
#set document(title: paper-title.text, author: authors)
#set page(paper: "a4", margin: (top: 23mm, bottom: 23mm, left: 24mm, right: 24mm),
  numbering: "1", number-align: center,
  header: context {
    if counter(page).get().first() > 1 {
      set text(size: 8.5pt, fill: rgb("#555555"))
      [Graded CN–SAV finite elements with nonsmooth initial data]
      line(length: 100%, stroke: 0.35pt + rgb("#aaaaaa"))
    }
  },
)
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.52em, spacing: 0.7em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)
#set math.equation(numbering: "(1)", supplement: [Eq.])
#show math.equation: set block(above: 0.75em, below: 0.75em)
#set figure(gap: 0.65em)
#let statement(name, title: none, body) = figure(
  body, kind: "statement", supplement: name, caption: title,
  numbering: "1", placement: none,
)
#show figure.where(kind: "statement"): it => align(left)[#block(
  breakable: true, above: 0.8em, below: 0.8em,
)[
  #strong[#it.supplement #context counter(figure.where(kind: "statement")).display(it.numbering)#if it.caption != none { [ (#it.caption.body)] }.] #it.body
]]
#let proof(body) = block(breakable: true, above: 0.45em, below: 0.65em)[
  *Proof.* #body #h(1fr) $square$
]
#let unnum(body) = { set math.equation(numbering: none); body }
#let blank = []
#let result-table(columns, headers, rows, caption, lab) = {
  let rendered = figure(
    table(
      columns: columns, align: center + horizon, inset: (x: 5pt, y: 6pt),
      stroke: none,
      table.hline(stroke: 0.6pt),
      table.header(..headers),
      table.hline(stroke: 0.4pt),
      ..rows.flatten(),
      table.hline(stroke: 0.6pt),
    ),
    caption: caption, kind: table, placement: none,
  )
  [#rendered#lab]
}
#let empty-panel(caption, lab, height: 43mm) = {
  let rendered = figure(
    rect(width: 100%, height: height, stroke: 0.45pt + rgb("#aaaaaa"), fill: none),
    caption: caption, placement: none,
  )
  [#rendered#lab]
}

#let bib-data = ```yaml
SXY2018:
  type: Article
  title: "The scalar auxiliary variable (SAV) approach for gradient flows"
  author: ["Shen, Jie", "Xu, Jie", "Yang, Jiang"]
  date: 2018
  page-range: 407-416
  serial-number:
    doi: "10.1016/j.jcp.2017.10.021"
  parent:
    title: "Journal of Computational Physics"
    volume: 353
LS2020:
  type: Article
  title: "Error Analysis of the SAV-MAC Scheme for the Navier–Stokes Equations"
  author: ["Li, Xiaoli", "Shen, Jie"]
  date: 2020
  page-range: 2465-2491
  serial-number:
    doi: "10.1137/19M1288267"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 58
    issue: 5
LLS2022:
  type: Article
  title: "New SAV-pressure correction methods for the Navier–Stokes equations: stability and error analysis"
  author: ["Li, Xiaoli", "Shen, Jie", "Liu, Zhengguang"]
  date: 2022
  page-range: 141-167
  serial-number:
    doi: "10.1090/mcom/3651"
  parent:
    title: "Mathematics of Computation"
    volume: 91
    issue: 333
DMSZ2023:
  type: Article
  title: "A variable time-step IMEX-BDF2 SAV scheme and its sharp error estimate for the Navier–Stokes equations"
  author: ["Di, Yana", "Ma, Yuheng", "Shen, Jie", "Zhang, Jiwei"]
  date: 2023
  page-range: 1143-1170
  serial-number:
    doi: "10.1051/m2an/2023007"
  parent:
    title: "ESAIM: Mathematical Modelling and Numerical Analysis"
    volume: 57
    issue: 3
LMW2021:
  type: Article
  title: "Second-Order Convergence of the Linearly Extrapolated Crank–Nicolson Method for the Navier–Stokes Equations with H¹ Initial Data"
  author: ["Li, Buyang", "Ma, Shu", "Wang, Na"]
  date: 2021
  page-range: 70
  serial-number:
    doi: "10.1007/s10915-021-01588-8"
  parent:
    title: "Journal of Scientific Computing"
    volume: 88
    issue: 3
HillSuli2000:
  type: Article
  title: "Approximation of the global attractor for the incompressible Navier–Stokes equations"
  author: ["Hill, Adrian T.", "Süli, Endre"]
  date: 2000
  page-range: 633-667
  serial-number:
    doi: "10.1093/imanum/20.4.633"
  parent:
    title: "IMA Journal of Numerical Analysis"
    volume: 20
    issue: 4
GuzmanNeilan2018:
  type: Article
  title: "Inf-Sup Stable Finite Elements on Barycentric Refinements Producing Divergence-Free Approximations in Arbitrary Dimensions"
  author: ["Guzmán, Johnny", "Neilan, Michael"]
  date: 2018
  page-range: 2826-2844
  serial-number:
    doi: "10.1137/17M1153467"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 56
    issue: 5
ChangShiue2024:
  type: Article
  title: "Unconditional H²-stability of the Euler implicit/explicit SAV-based scheme for the 2D Navier–Stokes equations with smooth or nonsmooth initial data"
  author: ["Chang, Teng-Yuan", "Shiue, Ming-Cheng"]
  date: 2024
  page-range: e23099
  serial-number:
    doi: "10.1002/num.23099"
  parent:
    title: "Numerical Methods for Partial Differential Equations"
    volume: 40
    issue: 5
LinShiue2025:
  type: Article
  title: "On the unconditional long-time L² stability of the SAV-BDF2 time-stepping schemes for the forced Navier–Stokes equations with nonsmooth initial data"
  author: ["Lin, Quen-Yi", "Shiue, Ming-Cheng"]
  date: 2025
  page-range: 109665
  serial-number:
    doi: "10.1016/j.aml.2025.109665"
  parent:
    title: "Applied Mathematics Letters"
    volume: 171
```

#align(center)[
  #text(size: 18pt, weight: "bold", paper-title)
  #if authors.len() > 0 { v(0.8em); authors.join(", ") }
  #if affiliations.len() > 0 { v(0.35em); text(size: 10pt, affiliations.join("; ")) }
]
#v(0.8em)
#block(inset: (left: 8mm, right: 8mm))[
  #align(center)[*Abstract*]
  We analyze a Crank–Nicolson finite element approximation of the two-dimensional
  Navier–Stokes equations in which both velocity factors in the convective term
  are extrapolated and an exponential scalar auxiliary variable (SAV) restores a
  coupled energy identity. The initial velocity is only assumed to belong to the
  solenoidal subspace of $H_0^1 (Omega)^2$; in particular, no $H^2$ regularity or
  higher-order compatibility at the initial time is imposed. Two backward Euler–SAV
  steps are followed by Crank–Nicolson steps on a mesh graded near zero with
  exponent $alpha in (3/4,1)$. We prove unique solvability and unconditional
  velocity–scalar energy stability for arbitrary positive steps. Under an explicit
  sufficient relation between the largest time step $tau$ and the mesh size $h$,
  the temporal velocity and scalar errors are uniformly of order $tau^2$, and the
  total velocity error is bounded by
  $C(tau^2+h^2 sigma(t_n)^(-1/2))$, where $sigma(t)=min(1,t)$.
  The sufficient relation is $tau^2<=c h$ for exactly divergence-free spaces
  and $tau^2<=c_epsilon h^(1+epsilon)$ for weakly divergence-free conforming
  mixed spaces under the stated spatial hypotheses,
  for any fixed $epsilon in (0,1/2]$.
  The proof combines integral residuals, cancellation in a joint error energy,
  and an induction that controls only the purely quadratic error.
  Nodal $H^1$ bounds, a weighted maximum-norm bound, and discrete time-derivative
  and Stokes-operator estimates follow from the error analysis.
  A reproducible numerical study is specified, with measured results left for completion.
]
#v(0.3em)
*Keywords:* Navier–Stokes equations; scalar auxiliary variable; Crank–Nicolson;
nonsmooth initial data; graded time mesh; finite element error analysis.

= Introduction <sec-intro>

Linearly implicit methods for incompressible flow offer a useful balance between
computational cost and stability. Their analysis becomes more delicate when the
initial velocity has only $H^1$ spatial regularity. Even in two dimensions,
an $H^1$ initial velocity need not generate bounded higher time derivatives near
$t=0$. A formally second-order formula therefore requires a consistency analysis
that resolves the initial layer.

Scalar auxiliary variable methods provide a way to treat nonlinear terms explicitly
while preserving a discrete energy structure. The approach was developed for
gradient flows by Shen, Xu, and Yang @SXY2018. For incompressible flow,
Li and Shen established a second-order SAV–MAC error analysis for sufficiently
regular solutions under a time-step restriction @LS2020.
Li, Shen, and Liu introduced pressure-correction methods
using the prescribed exponential auxiliary variable and proved unconditional energy
stability, together with a rigorous error analysis of their first-order method
@LLS2022. Variable-step SAV error analysis has also been developed for an IMEX–BDF2
discretization with periodic boundary conditions @DMSZ2023.

For nonsmooth initial data, the finite element analysis of Hill and Süli supplies
the time-weighted spatial approximation estimate that is used below @HillSuli2000.
The closest Crank–Nicolson result is due to Li, Ma, and Wang @LMW2021.
Their method uses two semi-implicit Euler steps and a locally refined temporal mesh.
In the subsequent convective term, the advecting velocity is extrapolated while
the transported velocity is evaluated at the current midpoint. They prove
second-order temporal convergence for solenoidal $H^1$ initial data without a
time-step–mesh coupling. The present method has a different nonlinear structure:
both velocity factors are extrapolated, and the SAV equation supplies the energy
cancellation. The earlier convergence theorem therefore does not directly apply
to this discretization.

Nonsmooth-data stability of SAV methods has already been studied. Chang and Shiue
analyze Euler implicit/explicit SAV methods with regularization steps
@ChangShiue2024, while Lin and Shiue study long-time stability of SAV–BDF2 methods
for nonsmooth data @LinShiue2025. These results motivate a distinction that is
essential here: an unconditional energy identity does not, by itself, provide a
uniform second-order error estimate for an explicitly extrapolated nonlinearity.

This paper gives a conditional second-order analysis for the exponential-SAV
Crank–Nicolson finite element method. The grading strategy and the spatial
initial-layer weight are adopted from established nonsmooth-data analysis.
The contribution is the treatment of the joint velocity–scalar error for the
double extrapolation and the resulting strong stability estimates. Three points
are central. First, the residual is formed by integrating the semidiscrete equation
over each time interval, so that third time derivatives are unnecessary.
Second, the scalar error equation is tested together with the velocity error
equation, and the SAV coupling cancels exactly. Third, the nonlinear difference is
split into terms involving the regularized semidiscrete solution and a purely
quadratic error. Only the latter is controlled by an inverse inequality.

The sufficient time-step–mesh condition is stated explicitly. For general
weakly divergence-free spaces, a two-dimensional interpolation argument gives
a family of conditions $tau^2<=c_epsilon h^(1+epsilon)$ with fixed
$epsilon in (0,1/2]$. Exact incompressibility improves the exponent to one.
No necessity or optimality of these conditions is asserted. In particular, the
result does not improve the uncoupled theorem of Li, Ma, and Wang for their
different scheme.

The paper is organized as follows. @sec-space states the spatial framework and
the semidiscrete estimates. @sec-scheme introduces the graded mesh, the SAV
scheme, and its implementation. @sec-main states the main error and stability
theorem. @sec-consistency and @sec-error provide the consistency and error
proofs. Strong stability is established in @sec-strong.
@sec-numerics specifies the numerical experiments.
A complete weighted semidiscrete smoothing argument is given in @sec-appendix.

= Functional setting and spatial approximation <sec-space>

== Continuous problem and notation

Let $Omega subset RR^2$ be a bounded polygonal domain for which the Dirichlet
Stokes problem has the regularity estimate
$norm(v)_(H^2)+norm(pi)_(H^1 slash RR)<=C norm(f)$.
We consider the unforced Navier–Stokes equations
$ cases(
  partial_t u - nu Delta u + (u dot nabla)u + nabla p = 0
    & "in " Omega times (0,T],
  nabla dot u = 0 & "in " Omega times (0,T],
  u = 0 & "on " partial Omega times (0,T],
  u(0)=u^0 & "in " Omega,
) $ <eq-pde>
where $nu>0$ and $T>0$ are fixed. Define
$ X=H_0^1 (Omega)^2, quad
  Q=L_0^2 (Omega), quad
  V={v in X: nabla dot v=0}. $ <eq-spaces>
Throughout, $u^0 in V$. The subclass $V ∩ L^infinity (Omega)^2$
is covered without an additional argument.

We write $(dot,dot)$ for the $L^2$ inner product,
$norm(v)=norm(v)_(L^2)$, and $norm(v)_1=norm(nabla v)$.
Poincaré's inequality makes the latter equivalent to the $H^1$ norm on $X$.
All constants are independent of the spatial mesh size and the time steps.
They may depend on $Omega,T,nu$, the initial $H^1$ norm, the fixed grading
parameter, the SAV parameter, and the uniform spatial approximation constants.
Constants in the weakly divergence-free result may also depend on the fixed
number $epsilon$.

For $a,b,c in X$, set
$ b(a,b,c)
  =1/2 (( (a dot nabla)b,c)-((a dot nabla)c,b))
  =((a dot nabla)b,c)+1/2 ((nabla dot a)b,c). $ <eq-trilinear>
Thus $b(a,b,c)=-b(a,c,b)$ and $b(a,b,b)=0$ for every $a in X$.
If $a$ is exactly divergence-free, this reduces to the ordinary convective form.

== Finite element assumptions

Let $X_h times Q_h subset X times Q$ be a fixed-degree conforming mixed finite
element family on shape-regular, quasi-uniform triangulations.
The following properties are imposed uniformly in $h$.

+ *Inverse and inf-sup estimates.* The usual two-dimensional inverse estimates
  hold, and the mixed pair has an inf-sup constant bounded away from zero.
+ *Fortin approximation.* There is a projection $Pi_h:X->X_h$ satisfying
  $(nabla dot (Pi_h v-v),q_h)=0$ for every $q_h in Q_h$, with
  $ norm(v-Pi_h v)+h norm(v-Pi_h v)_1
      <=C h^s norm(v)_(H^s), quad s=1,2, $ <eq-fortin-approx>
  and $norm(Pi_h v)_(W^(1,q))<=C_q norm(v)_(W^(1,q))$
  for the finite exponents required below, in particular $q=2,4$.
+ *Pressure and Stokes approximation.* The pressure space has its standard
  first-order $L^2$ approximation property for $H^1$ pressures. The velocity
  component $R_h (v,pi)$ of the mixed Stokes projection satisfies
  $ norm(v-R_h (v,pi))+h norm(v-R_h (v,pi))_1
      <=C h^2(norm(v)_(H^2)+norm(pi)_(H^1 slash RR)) $ <eq-stokes-approx>
  for solenoidal $v in H^2 ∩ X$ and $pi in H^1 slash RR$.
  The pressure requirement can be omitted in the exactly divergence-free
  velocity formulation.

Define
$ V_h={v_h in X_h:(nabla dot v_h,q_h)=0 " for every " q_h in Q_h}. $ <eq-Vh>
The main argument permits $V_h$ to be only weakly divergence-free.
An improved estimate will be proved when $V_h subset V$.
The standard Taylor–Hood family falls in the former category under the stated
mesh and projection hypotheses; it should not be treated as exactly
divergence-free. Divergence-free pairs on barycentric refinements provide
examples of the second setting, subject to the approximation assumptions
above @GuzmanNeilan2018.

Let $P_h:L^2 (Omega)^2->V_h$ denote the orthogonal projection and define
$ (A_h v_h,w_h)=(nabla v_h,nabla w_h), quad
  (B_h (a_h,b_h),w_h)=b(a_h,b_h,w_h). $ <eq-operators>
The discrete nonlinear operator is defined by this Riesz representation.
For a weakly divergence-free space it includes the divergence correction
in @eq-trilinear.

The discrete dual norm is
$ norm(f)_(-1,h)
   =sup_(0!=v_h in V_h) abs(lr(⟨f,v_h⟩))/norm(v_h)_1. $ <eq-dual>
In particular, $norm(A_h v_h)_(-1,h)=norm(v_h)_1$.
The hypotheses imply
$ norm(P_h v)_1<=C norm(v)_1, quad v in V, $ <eq-Ph-stable>
and
$ norm(v_h)_1<=C h^(-1)norm(v_h), quad
  norm(A_h v_h)<=C h^(-1)norm(v_h)_1<=C h^(-2)norm(v_h). $ <eq-inverse>
For completeness, @eq-Ph-stable follows by taking a divergence-preserving
first-order approximant $v_I in V_h$, using
$norm(P_h v-v_I)<=norm(v-v_I)$, and then applying @eq-inverse
and @eq-fortin-approx.

#statement([Lemma], title: [Discrete interpolation and convection estimates])[
Under the spatial hypotheses, the discrete Sobolev inequalities
$ norm(nabla v_h)_(L^4)
     <=C norm(v_h)_1^(1/2)norm(A_h v_h)^(1/2), quad
  norm(v_h)_(L^infinity)
     <=C norm(v_h)^(1/2)norm(A_h v_h)^(1/2) $ <eq-discrete-GN>
hold. Moreover,
$ norm(B_h (a,b))_(-1,h)<=C norm(a)_1 norm(b)_1, $ <eq-B111>
$ norm(B_h (d,x)+B_h (x,d))_(-1,h)
  <=C (norm(x)_(L^infinity)+norm(nabla x)_(L^4))norm(d), $ <eq-B-linear>
and
$ norm(B_h (a,b))+norm(B_h (b,a))
  <= C lr((norm(a)^(1/2)norm(a)_1^(1/2)norm(b)_1^(1/2)
       +norm(a)_1 norm(b)^(1/2)))norm(A_h b)^(1/2). $ <eq-B-L2>
For $0<h<=1$, the purely quadratic term satisfies
$ norm(B_h (d,d))_(-1,h)<=C h^(-1)norm(d)^2
    quad "if " V_h subset V, $ <eq-B-exact>
whereas for every fixed $epsilon in (0,1/2]$,
$ norm(B_h (d,d))_(-1,h)<=C_epsilon h^(-1-epsilon)norm(d)^2
    quad "for general " V_h. $ <eq-B-weak>
] <lem-discrete>

#proof[
The two interpolation inequalities are the discrete Stokes inequalities of
Li, Ma, and Wang @LMW2021, Lemma 3.2. We recall the lifting argument under
the stated hypotheses. Let $(z,pi)$ solve the continuous Stokes problem with
right-hand side $A_h v_h$. Its mixed Stokes approximation has velocity $v_h$,
and hence
$ norm(z-v_h)+h norm(z-v_h)_1<=C h^2 norm(A_h v_h), quad
  norm(z)_(H^2)+norm(pi)_(H^1 slash RR)<=C norm(A_h v_h). $
Moreover, by @eq-Ph-stable,
$ norm(z)_1^2=(A_h v_h,z)=(A_h v_h,P_h z)
    =(nabla v_h,nabla P_h z)<=C norm(v_h)_1 norm(z)_1. $
Split $v_h=Pi_h z+(v_h-Pi_h z)$.
The $W^(1,4)$ stability of $Pi_h$, continuous interpolation, and inverse
estimates give
$ norm(nabla v_h)_(L^4)
  <=C norm(z)_1^(1/2)norm(z)_(H^2)^(1/2)
       +C h^(-1/2)norm(v_h-Pi_h z)_1
  <=C norm(v_h)_1^(1/2)norm(A_h v_h)^(1/2)
       +C h^(1/2)norm(A_h v_h). $
The last term is absorbed using @eq-inverse.
For the second inequality, the continuous two-dimensional
Gagliardo–Nirenberg inequality and the first inequality give
$ norm(v_h)_(L^infinity)
   <=C norm(v_h)^(1/3)norm(nabla v_h)_(L^4)^(2/3)
   <=C norm(v_h)^(1/3)norm(v_h)_1^(1/3)norm(A_h v_h)^(1/3). $
Now use $norm(v_h)_1^2=(A_h v_h,v_h)<=norm(A_h v_h)norm(v_h)$.
This proof does not require $L^infinity$ stability of either projection.

We give the nonlinear estimates because the difference between exact and
weak incompressibility matters here.

The continuous embeddings $H_0^1->L^4$ and the skew form give @eq-B111.
For @eq-B-linear, write
$ b(d,x,v)
   =1/2 (((d dot nabla)x,v)-((d dot nabla)v,x)). $
Hölder's inequality bounds the two terms by
$C norm(d)(norm(nabla x)_(L^4)+norm(x)_(L^infinity))norm(v)_1$.
The identity $b(x,d,v)=-b(x,v,d)$ gives the same bound for the other term.
The strong estimate @eq-B-L2 follows from
$ norm(B_h (a,b))+norm(B_h (b,a))
   <=C (norm(a)_(L^4)norm(nabla b)_(L^4)
             +norm(a)_1 norm(b)_(L^infinity)) $
and @eq-discrete-GN.

If $d$ is exactly divergence-free, integration by parts gives
$ abs(b(d,d,v))
  =abs(((d dot nabla)v,d))
  <=norm(d)_(L^4)^2 norm(v)_1
  <=C norm(d)norm(d)_1 norm(v)_1. $
This proves @eq-B-exact by the inverse estimate.

For a general $d in V_h$, fix $epsilon in (0,1/2]$ and let
$r=2/(1-epsilon)$, $q=2/epsilon$. Then
$1/r+1/2+1/q=1$. The skew form yields
$ abs(b(d,d,v))
  <=C (norm(d)_(L^r)norm(d)_1 norm(v)_(L^q)
       +norm(d)_(L^4)^2 norm(v)_1). $
The continuous two-dimensional interpolation estimate gives
$ norm(d)_(L^r)<=C_epsilon norm(d)^(1-epsilon)norm(d)_1^epsilon
      <=C_epsilon h^(-epsilon)norm(d), $
while $norm(v)_(L^q)<=C_epsilon norm(v)_1$.
The $L^4$ term is bounded by $C h^(-1)norm(d)^2norm(v)_1$.
Since $h<=1$, @eq-B-weak follows.
The endpoint $epsilon=0$ is not included, since it would require
$H^1->L^infinity$ in two dimensions.
]

== Semidiscrete solution and initial-layer estimates

Let $w(t)=u_h (t) in V_h$ be the exact solution of the finite element
semidiscretization
$ w'(t)+nu A_h w(t)+B_h (w(t),w(t))=0, quad w(0)=P_h u^0. $ <eq-semidiscrete>
Its continuous scalar companion is
$ s(t)=exp(-gamma t), quad gamma>0. $ <eq-scalar-exact>
The choice $gamma=1/T$ recovers the usual exponential normalization.
Skew symmetry implies $b(w,w,w)=0$, so the companion scalar solves
$s'=-gamma s$ with $s(0)=1$.

#statement([Lemma], title: [Uniform semidiscrete smoothing])[
Let $u^0 in V$ and $sigma(t)=min(1,t)$. Then
$ sup_(0<=t<=T) norm(w(t))_1
  +sup_(0<t<=T) sigma(t)^(1/2)(norm(A_h w(t))+norm(w'(t)))<=C, $ <eq-smoothing-base>
$ norm(w'(t))_1<=C sigma(t)^(-1), quad
  norm(w''(t))_1<=C sigma(t)^(-2), quad 0<t<=T. $ <eq-smoothing-high>
The constants are independent of $h$.
] <lem-smoothing>

These are the standard semidiscrete initial-layer estimates. The two $H^1$
time-derivative bounds are stated, in the unit-viscosity normalization, in
@LMW2021, Lemma 2.2. A weighted energy proof for the skew formulation
on weakly divergence-free spaces is included in @sec-appendix.
In particular, no uniform bound on $w'(0)$ or $A_h w(0)$ is required.

#statement([Lemma], title: [Semidiscrete spatial error])[
Under the stated spatial approximation and Stokes regularity hypotheses,
$ norm(u(t)-w(t))+h norm(u(t)-w(t))_1
   <=C h^2 sigma(t)^(-1/2), quad 0<t<=T. $ <eq-spatial-error>
] <lem-spatial>

#proof[
This is the semidiscrete finite element approximation theorem of Hill and Süli
@HillSuli2000, Theorem 4.5, with the $L^2$ projection as the initial value.
The pressure approximation condition is unnecessary when $V_h subset V$,
as explained in their spatial discretization framework.
The fixed positive viscosity is absorbed by time and velocity rescaling.
This is an evolution estimate; it is not inferred solely from pointwise
elliptic approximation of $u(t)$.
]

= The graded CN–SAV method <sec-scheme>

== Time mesh and extrapolation

Let $0=t_0<t_1<dots<t_N=T$, $k_n=t_n-t_(n-1)$, and
$tau=max_(1<=n<=N) k_n$. Fix
$ alpha in (3/4,1), quad kappa=1/(1-alpha)>4. $ <eq-alpha>
We use meshes satisfying
$ k_1=k_2=delta asymp T(tau/T)^kappa, quad
  k_n asymp tau(t_(n-1)/T)^alpha quad (n>=3), $ <eq-grading>
with uniformly bounded adjacent step ratios and
$t_n asymp t_(n-1) asymp t_(n-2)$ for $n>=3$.
Here and below, $a asymp b$ means two-sided inequalities with positive constants
independent of $N$.

For implementation, an explicit mesh with these properties is
$ a_n=1+(n-2)/kappa, quad D_N=1+a_N^kappa, quad delta=T/D_N, $
$ t_0=0, quad t_1=delta, quad
  t_n=delta(1+a_n^kappa) quad (2<=n<=N). $ <eq-explicit-grid>
It reaches $T$ exactly and has $k_1=k_2=delta$; no terminal step is truncated.
The mean value theorem gives $k_n=delta xi_n^(kappa-1)$ with
$xi_n in (a_(n-1),a_n)$ for $n>=3$.
The steps are nondecreasing, $1<k_3/k_2<e-1$, and
$1<=k_n/k_(n-1)<e$ for $n>=4$.
Writing $tau_*=T D_N^(-1/kappa)$ shows
$k_n asymp tau_*(t_(n-1)/T)^alpha$ and
$tau asymp tau_* asymp T/N$, which proves @eq-grading.
The constants may depend on $kappa$.

For any sequence $v^n$, define
$ partial_n v=(v^n-v^(n-1))/k_n, quad
  overline(v)^n=(v^n+v^(n-1))/2, $
$ r_n=k_n/k_(n-1), quad m_n=(t_n+t_(n-1))/2, quad
  tilde(v)^n=(1+r_n/2)v^(n-1)-(r_n/2)v^(n-2) quad (n>=3). $ <eq-time-notation>
For an exact function, superscripts denote its nodal values.
Set $beta_n=exp(gamma t_n)$ for $n=1,2$ and
$beta_n=exp(gamma m_n)$ for $n>=3$.

== Two startup steps and the Crank–Nicolson steps

Initialize $U^0=P_h u^0$ and $S^0=1$.
The first two steps are backward Euler–SAV steps:
$ cases(
  partial_n U+nu A_h U^n+beta_n S^n B_h (U^(n-1),U^(n-1))=0,
  partial_n S+gamma S^n=beta_n b(U^(n-1),U^(n-1),U^n),
) quad n=1,2. $ <eq-startup>
For $n>=3$, use
$ cases(
  partial_n U+nu A_h overline(U)^n
       +beta_n overline(S)^n B_h (tilde(U)^n,tilde(U)^n)=0,
  partial_n S+gamma overline(S)^n
       =beta_n b(tilde(U)^n,tilde(U)^n,overline(U)^n).
) $ <eq-CN>
Both equations are solved together. Because all arguments of $B_h$ are already
known, this is a linear system for $(U^n,S^n)$.
For general mixed spaces, every occurrence of $b$ is the same skew form
@eq-trilinear.

#statement([Proposition], title: [Solvability and unconditional joint energy stability])[
The method has a unique solution for every positive time step and every $h>0$.
Let $cal(H)^n=norm(U^n)^2+abs(S^n)^2$. At the startup steps,
$ cal(H)^n-cal(H)^(n-1)
  +norm(U^n-U^(n-1))^2+abs(S^n-S^(n-1))^2
  +2nu k_n norm(U^n)_1^2+2gamma k_n abs(S^n)^2=0. $ <eq-energy-BE>
At the Crank–Nicolson steps,
$ cal(H)^n-cal(H)^(n-1)
  +2nu k_n norm(overline(U)^n)_1^2
  +2gamma k_n abs(overline(S)^n)^2=0. $ <eq-energy-CN>
In particular, $cal(H)^n<=cal(H)^0$, without a step-ratio or mesh condition.
] <prop-energy>

#proof[
Test the velocity equation by $2k_n U^n$ and the scalar equation by
$2k_n S^n$ at a startup step, and add. The two nonlinear terms cancel.
The identity $2(a-b,a)=norm(a)^2-norm(b)^2+norm(a-b)^2$
gives @eq-energy-BE. At a Crank–Nicolson step use
$2k_n overline(U)^n$ and $2k_n overline(S)^n$ instead; then
$2(a-b,(a+b)/2)=norm(a)^2-norm(b)^2$ gives @eq-energy-CN.

For uniqueness, subtract two solutions with the same history. If their endpoint
differences are $(W,Z)$, the same cancellation yields
$ k_n^(-1)(norm(W)^2+Z^2)+theta nu norm(W)_1^2+theta gamma Z^2=0, $
where $theta=1$ for startup and $theta=1/2$ for Crank–Nicolson.
Hence $W=0$ and $Z=0$. The finite-dimensional square linear system is therefore
invertible, which also proves existence.
]

== An implementation with two Stokes solves

The following elimination formula specifies the algorithm without a nonlinear
iteration. In either type of step, let $theta$ have the value used above and set
$ Q_n=theta U^n+(1-theta)U^(n-1), quad
  Sigma_n=theta S^n+(1-theta)S^(n-1). $
Take $Y_n=U^(n-1)$ at startup and $Y_n=tilde(U)^n$ afterwards, and put
$G_n=B_h (Y_n,Y_n)$. With
$ L_n=I+theta k_n nu A_h, quad
  a=L_n^(-1)U^(n-1), quad d=L_n^(-1)G_n, $
the scalar and velocity are
$ Sigma_n=
    (S^(n-1)+theta k_n beta_n (G_n,a)) /
    (1+theta k_n gamma+(theta k_n beta_n)^2(G_n,d)), quad
  Q_n=a-theta k_n beta_n Sigma_n d. $ <eq-elimination>
Recover $U^n=(Q_n-(1-theta)U^(n-1))/theta$ and
$S^n=(Sigma_n-(1-theta)S^(n-1))/theta$.
Since $(G_n,L_n^(-1)G_n)>=0$, the denominator is at least
$1+theta k_n gamma>0$.
The two applications of $L_n^(-1)$ are mixed Stokes solves with the same matrix
within a step. The matrix generally changes when $k_n$ changes.
The expressions involving $G_n$ can be assembled as trilinear forms, without
forming its Riesz representation explicitly.

= Main error and strong stability theorem <sec-main>

Define the temporal errors, including the scalar error, by
$ e^n=w(t_n)-U^n, quad z^n=s(t_n)-S^n, quad
  cal(E)^n=norm(e^n)^2+abs(z^n)^2. $ <eq-error-def>
In particular, $e^0=0$ and $z^0=0$.

#statement([Theorem], title: [Second-order temporal convergence and strong stability])[
Suppose that the assumptions of @sec-space hold, $u^0 in V$, and the temporal
mesh satisfies @eq-alpha–@eq-grading and the stated ratio bounds.
There exist positive constants $tau_0$, $h_0$, and a sufficiently small
coupling constant, independent of $h$, $tau$, and $n$, such that the following
statements hold for $tau<=tau_0$ and $0<h<=h_0<=1$.

For exactly divergence-free spaces, assume
$ tau^2<=c_* h, quad V_h subset V. $ <eq-coupling-exact>
For general mixed spaces, fix any $epsilon in (0,1/2]$ and instead assume
$ tau^2<=c_epsilon h^(1+epsilon). $ <eq-coupling-weak>
Then
$ max_(0<=n<=N) cal(E)^n
  +sum_(n=1)^2 k_n (nu norm(e^n)_1^2+gamma abs(z^n)^2)
  +sum_(n=3)^N k_n (nu norm(overline(e)^n)_1^2
                        +gamma abs(overline(z)^n)^2)
  <=C tau^4. $ <eq-main-temporal>
For $1<=n<=N$, the total velocity error satisfies
$ norm(u(t_n)-U^n)<=C(tau^2+h^2 sigma(t_n)^(-1/2)), quad
  abs(exp(-gamma t_n)-S^n)<=C tau^2. $ <eq-main-total>
In addition,
$ max_(0<=n<=N)(norm(U^n)_1^2+abs(S^n)^2)
  +max_(1<=n<=N) sigma(t_n)^(1/2)norm(U^n)_(L^infinity)^2<=C, $ <eq-main-nodes>
$ sum_(n=1)^2 k_n norm(A_h U^n)^2
  +sum_(n=3)^N k_n norm(A_h overline(U)^n)^2
  +sum_(n=1)^N k_n (norm(partial_n U)^2+abs(partial_n S)^2)<=C. $ <eq-main-strong>
] <thm-main>

The constants may grow as $epsilon$ tends to zero; @eq-coupling-weak is a
family of estimates for fixed positive $epsilon$, not its endpoint limit.
The coupling conditions are sufficient conditions for this proof.
They are not needed for @prop-energy, and no claim of their necessity is made.
The maximum-norm estimate is weighted at $t=0$. Neither an unweighted
nodal $L^infinity$ bound nor a pointwise nodal $A_h U^n$ bound is asserted.
The theorem concerns nodal velocity and scalar errors; it does not assert a
pressure error estimate or an error bound for an arbitrary temporal reconstruction.

The proof is developed in @sec-consistency–@sec-strong.

= Consistency estimates without derivatives at zero <sec-consistency>

== Integral identities on one and two intervals

We first record identities that will be applied in $H_0^1$ and in the discrete
dual space. They hold for twice differentiable Banach-space-valued functions
on intervals away from zero. Put $a=t_(n-1)$, $b=t_n$, $c=t_(n-2)$,
$k=b-a$, $ell=a-c$, and $m=(a+b)/2$. Write
$f_("av")=k^(-1)integral_a^b f(t) dif t$.
Twice integrating $f''$ gives
$ (f(b)+f(a))/2-f_("av")
    =1/(2k) integral_a^b (t-a)(b-t) f''(t) dif t, $ <eq-kernel-trap>
$ f_("av")-f(m)
    =1/(2k) lr((integral_a^m (t-a)^2 f''(t) dif t
                   +integral_m^b (b-t)^2 f''(t) dif t)), $ <eq-kernel-mid>
and
$ (1+k/(2ell))f(a)-k/(2ell)f(c)-f(m)
    =-k/(2ell) integral_c^a (t-c) f''(t) dif t
      -integral_a^m (m-t) f''(t) dif t. $ <eq-kernel-extra>
These formulas can first be proved for scalar functions and then verified
after applying an arbitrary continuous linear functional.
Bounded step ratios and node comparability imply, by @lem-smoothing,
$ norm(tilde(w)^n-w(m_n))_1
     +norm(overline(w)^n-w_("av")^n)_1
     +norm(overline(w)^n-tilde(w)^n)_1
       <=C k_n^2 sigma(t_(n-2))^(-2), quad n>=3. $ <eq-interp-error>
Here $w_("av")^n=k_n^(-1)integral_(t_(n-1))^(t_n) w(t) dif t$.
For the third difference one also uses the analogous midpoint formula for
$(w(t_n)+w(t_(n-1)))/2-w(m_n)$.
No such identity is applied across $t=0$.

== Exact residuals

Insert $(w(t_n),s(t_n))$ into @eq-startup and @eq-CN, and denote the left-hand
side residuals, after moving the scalar coupling to the left, by
$R_v^n$ and $R_s^n$.
For $n>=3$, abbreviate $X_n=tilde(w)^n$ and $W_n=overline(w)^n$.
Since
$ c_n=beta_n overline(s)^n=cosh(gamma k_n/2), $ <eq-scalar-factor>
integration of @eq-semidiscrete yields the exact expressions
$ R_v^n=nu A_h (W_n-w_("av")^n)
       +c_n B_h (X_n,X_n)
       -1/k_n integral_(t_(n-1))^(t_n) B_h (w(t),w(t)) dif t, $ <eq-Rv-CN>
$ R_s^n=gamma(overline(s)^n-s_("av")^n)
             -beta_n b(X_n,X_n,W_n-X_n). $ <eq-Rs-CN>
The last identity uses $b(X_n,X_n,X_n)=0$.
In particular, the scalar prefactor is $cosh(gamma k_n/2)$, not one;
its second-order defect must be included in $R_v^n$.

For $n=1,2$, the endpoint identity $beta_n s(t_n)=1$ instead gives
$ R_v^n=nu A_h (w^n-w_("av")^n)
       +B_h (w^(n-1),w^(n-1))
       -1/k_n integral_(t_(n-1))^(t_n) B_h (w(t),w(t)) dif t, $ <eq-Rv-BE>
$ R_s^n=gamma(s^n-s_("av")^n)
       -beta_n b(w^(n-1),w^(n-1),w^n). $ <eq-Rs-BE>
All integrals at these steps are meaningful using only the bounded $H^1$ norm
of the semidiscrete velocity.

#statement([Lemma], title: [Weighted residual sum])[
Let $rho_n^2=norm(R_v^n)_(-1,h)^2+abs(R_s^n)^2$. Then
$ rho_n<=C quad (n=1,2), quad
  rho_n<=C k_n^2 sigma(t_(n-2))^(-2) quad (n>=3), $ <eq-residual-point>
and
$ sum_(n=1)^N k_n rho_n^2<=C tau^4. $ <eq-residual-sum>
] <lem-residual>

#proof[
At startup, @eq-B111, @eq-Rv-BE, and @eq-Rs-BE, together with
$sup_t norm(w(t))_1<=C$, immediately give $rho_n<=C$.
In particular, this bound does not assert $rho_n=O(k_n)$ or use $w'(0)$.

For $n>=3$, set $F(t)=B_h (w(t),w(t))$. Bilinearity gives
$ F''(t)=B_h (w''(t),w(t))
           +2B_h (w'(t),w'(t))+B_h (w(t),w''(t)). $
By @eq-B111 and @lem-smoothing,
$ norm(F''(t))_(-1,h)<=C sigma(t)^(-2). $
Apply @eq-kernel-mid to $F$, and @eq-interp-error to the first two velocity
arguments. The difference
$B_h (X_n,X_n)-B_h (w(m_n),w(m_n))$
is bounded in the dual norm by $C norm(X_n-w(m_n))_1$.
Moreover, $abs(c_n-1)<=C k_n^2$ and $norm(B_h (X_n,X_n))_(-1,h)<=C$.
Together with $norm(A_h v)_(-1,h)=norm(v)_1$, this proves the bound on $R_v^n$.
The scalar trapezoidal defect is $O(k_n^2)$, and
$abs(b(X_n,X_n,W_n-X_n))<=C norm(W_n-X_n)_1$.
This proves @eq-residual-point.

Since $k_1=k_2=delta$, the startup contribution is $O(delta)$.
For the remaining steps, @eq-grading and node comparability give
$ sum_(n=3)^N k_n^5 sigma(t_(n-2))^(-4)
    <=C tau^4 sum_(n=3)^N k_n sigma(t_(n-1))^(4alpha-4)
    <=C tau^4 lr((1+integral_0^T sigma(t)^(4alpha-4) dif t)). $ <eq-residual-integral>
The integral is finite precisely when $alpha>3/4$ within this argument.
Also $delta<=C tau^kappa<=C tau^4$ for $tau$ bounded and $kappa>4$.
This proves @eq-residual-sum.
]

The strict grading threshold follows from an integrability condition, rather
than from a bounded third time derivative. At $alpha=3/4$ the displayed
majorant has a logarithmic divergence. A second-order endpoint theorem would
require a different argument; it is not included here.

#block(breakable: false)[
= The joint velocity–scalar error estimate <sec-error>

== Error identity and cancellation

To treat both step types together, use the following notation:

#figure(
  table(columns: (1fr, 1fr, 1.3fr), align: center + horizon,
    inset: (x: 5pt, y: 5pt), stroke: none,
    table.hline(stroke: 0.6pt),
    table.header([Quantity], [Startup, $n=1,2$], [Crank–Nicolson, $n>=3$]),
    table.hline(stroke: 0.4pt),
    [$X_n$], [$w^(n-1)$], [$tilde(w)^n$],
    [$Y_n$], [$U^(n-1)$], [$tilde(U)^n$],
    [$q_n$, $Q_n$], [$w^n$, $U^n$], [$overline(w)^n$, $overline(U)^n$],
    [$zeta_n$, $Sigma_n$], [$s^n$, $S^n$], [$overline(s)^n$, $overline(S)^n$],
    [$e_*^n$, $z_*^n$], [$e^n$, $z^n$], [$overline(e)^n$, $overline(z)^n$],
    table.hline(stroke: 0.6pt),
  ), caption: [Unified notation for the two types of steps.], kind: table,
  placement: none,
) <tab-error-notation>
]

Set
$ d_n=X_n-Y_n, quad
  D_n=B_h (X_n,X_n)-B_h (Y_n,Y_n). $ <eq-nonlinear-difference>
Subtracting the numerical equations from the exact residual equations gives
$ partial_n e+nu A_h e_*^n
     =R_v^n-beta_n zeta_n D_n-beta_n z_*^n B_h (Y_n,Y_n), $ <eq-error-velocity>
$ partial_n z+gamma z_*^n
     =R_s^n+beta_n lr(⟨D_n,q_n⟩)
              +beta_n lr(⟨B_h (Y_n,Y_n),e_*^n⟩). $ <eq-error-scalar>
The decomposition in the velocity equation deliberately retains the exact
scalar $zeta_n$ in front of $D_n$.

Let $J_n=norm(e^n-e^(n-1))^2+abs(z^n-z^(n-1))^2$ at startup and
$J_n=0$ afterwards. Testing @eq-error-velocity by $2k_n e_*^n$ and
@eq-error-scalar by $2k_n z_*^n$ yields
$ &cal(E)^n-cal(E)^(n-1)+J_n
       +2nu k_n norm(e_*^n)_1^2+2gamma k_n abs(z_*^n)^2
  \ &quad =2k_n lr(( lr(⟨R_v^n,e_*^n⟩)+R_s^n z_*^n
       -beta_n zeta_n lr(⟨D_n,e_*^n⟩)
       +beta_n z_*^n lr(⟨D_n,q_n⟩) )). $ <eq-joint-identity>
The terms containing $z_*^n B_h (Y_n,Y_n)$ cancel exactly.
Since $norm(q_n)_1<=C$, $abs(zeta_n)<=1$, and $beta_n<=exp(gamma T)$,
Young's inequality, with the positive scalar damping $gamma$, gives
$ cal(E)^n-cal(E)^(n-1)+J_n
       +nu k_n norm(e_*^n)_1^2+gamma k_n abs(z_*^n)^2
   <=C k_n lr((rho_n^2+norm(D_n)_(-1,h)^2)). $ <eq-joint-inequality>
The constant depends on fixed $nu$ and $gamma$, but not on the numerical
velocity. This identity is the reason to estimate the two errors jointly.

== The two startup errors

At the first step $d_1=0$ and $D_1=0$. Hence
$ cal(E)^1+delta nu norm(e^1)_1^2+delta gamma abs(z^1)^2<=C delta. $
It follows both that $cal(E)^1<=C delta$ and that $norm(e^1)_1<=C$.
Consequently $norm(U^1)_1<=C$.
At the second step,
$ D_2=B_h (e^1,w^1)+B_h (U^1,e^1), $
so @eq-B111 gives $norm(D_2)_(-1,h)<=C$ without an inverse estimate.
Summing @eq-joint-inequality for the first two steps therefore yields
$ cal(E)^1+cal(E)^2
   +sum_(n=1)^2 k_n (nu norm(e^n)_1^2+gamma abs(z^n)^2)
     <=C delta<=C tau^4. $ <eq-startup-errors>
The individual $L^2$ error is controlled here by $C delta^(1/2)$.
An $O(delta)$ error bound is neither used nor needed.

== Controlling the extrapolated nonlinear difference

For $n>=3$, write $X=X_n$ and $d=d_n=tilde(e)^n$. Bilinearity gives
$ D_n=B_h (d,X)+B_h (X,d)-B_h (d,d). $ <eq-D-split>
The semidiscrete smoothing estimates and bounded extrapolation coefficients
imply
$ norm(X)_1<=C, quad norm(A_h X)<=C sigma(t_(n-2))^(-1/2). $
By @eq-discrete-GN and @eq-B-linear,
$ norm(B_h (d,X)+B_h (X,d))_(-1,h)
      <=C sigma(t_(n-2))^(-1/4)norm(d). $ <eq-D-linear>
Only the quadratic term involves two error factors.

To combine the two spatial settings, let
$ chi=cases(1 & "if " V_h subset V,
             1+epsilon & "for a fixed " epsilon in (0,1/2] " otherwise"). $
The corresponding part of @lem-discrete gives
$ norm(B_h (d,d))_(-1,h)<=C_chi h^(-chi)norm(d)^2. $ <eq-D-quadratic>
Suppose inductively that $cal(E)^j<=M tau^4$ for all $j<n$.
The ratio bound then yields
$ norm(d)<=C_r M^(1/2)tau^2. $
Choose the coupling constant so that
$ C_chi C_r M^(1/2)tau^2 h^(-chi)<=1. $ <eq-ball-condition>
Under this condition, @eq-D-linear and @eq-D-quadratic imply
$ norm(D_n)_(-1,h)^2
    <=C(1+sigma(t_(n-2))^(-1/2))
             (cal(E)^(n-1)+cal(E)^(n-2)). $ <eq-D-final>
After the smallness condition has been imposed, the constant in this last
estimate is independent of $M$.

== Discrete Gronwall argument and closure of the induction

Put $a_n=1+sigma(t_(n-2))^(-1/2)$ for $n>=3$. Node comparability gives
$ sum_(n=3)^N k_n a_n<=C lr((T+integral_0^T sigma(t)^(-1/2) dif t))<=C. $ <eq-integrable-coefficient>
Combining @eq-joint-inequality with @eq-D-final, and temporarily dropping
the nonnegative dissipation terms, yields
$ cal(E)^n<=cal(E)^(n-1)+C k_n rho_n^2
                    +C k_n a_n (cal(E)^(n-1)+cal(E)^(n-2)). $
Thus, for $F_n=max_(0<=j<=n) cal(E)^j$,
$ F_n<=(1+C k_n a_n)F_(n-1)+C k_n rho_n^2. $
Iterating and using $1+x<=exp(x)$, @eq-startup-errors,
@eq-residual-sum, and @eq-integrable-coefficient gives
$ F_n<=exp(C sum_(j=3)^n k_j a_j)
             lr((F_2+C sum_(j=3)^n k_j rho_j^2))
       <=C_G tau^4. $ <eq-gronwall-bound>

For a noncircular choice of constants, first calculate $C_G$ using the
fixed unit bound on the quadratic coefficient in @eq-ball-condition.
Choose $M$ larger than twice this constant and the startup constant.
Then choose the coupling constant small enough that @eq-ball-condition holds
for this fixed $M$.
The estimate @eq-gronwall-bound is strictly stronger than the induction
assumption at the new index. The startup estimate supplies the base case,
so the induction reaches $N$.

Finally, sum @eq-joint-inequality and use the proved maximum error bound in
@eq-D-final. The nonlinear sum is at most
$C tau^4 sum_(n=3)^N k_n a_n<=C tau^4$.
Together with @eq-startup-errors, this proves @eq-main-temporal.
The triangle inequality and @lem-spatial give @eq-main-total.
In particular, the spatial error enters only after the temporal induction;
an inverse inequality is never applied to the total continuous-to-discrete error.

= Strong stability of the numerical solution <sec-strong>

The following argument uses the already established temporal error bound.
Consequently it introduces no additional bootstrap assumption into
@sec-error.

== Nodal spatial norms

By @eq-inverse and @eq-main-temporal,
$ norm(e^n)_1<=C h^(-1)norm(e^n)<=C tau^2/h. $
Both @eq-coupling-exact and @eq-coupling-weak imply $tau^2/h<=C$ for $h<=1$.
The semidiscrete $H^1$ bound therefore yields
$ max_(0<=n<=N)norm(U^n)_1<=C. $ <eq-strong-H1>
The nodal scalar bound is already supplied by @prop-energy.
The two-dimensional maximum-norm inverse estimate and @eq-discrete-GN give,
for $n>=1$,
$ norm(U^n)_(L^infinity)
   <=norm(w(t_n))_(L^infinity)+C h^(-1)norm(e^n)
   <=C sigma(t_n)^(-1/4)+C tau^2/h
   <=C sigma(t_n)^(-1/4). $ <eq-strong-Linfty>
This proves @eq-main-nodes. The time weight cannot be discarded using this
argument, even if the continuous initial velocity also belongs to $L^infinity$.

== Summability of the explicit convective load

Recall $G_n=B_h (Y_n,Y_n)$ from @eq-elimination.
For $n>=3$, put $X=tilde(w)^n$ and $d=tilde(e)^n$, so $Y_n=X-d$.
We have
$ norm(d)<=C tau^2, quad norm(d)_1<=C tau^2/h, quad
  norm(A_h d)<=C tau^2/h^2, $
and $norm(X)+norm(X)_1<=C$,
$norm(A_h X)<=C sigma(t_(n-2))^(-1/2)$.
Using @eq-B-L2 with equal arguments first gives
$ norm(B_h (X,X))<=C sigma(t_(n-2))^(-1/4). $
For the cross terms, the same estimate gives
$ norm(B_h (d,X))+norm(B_h (X,d))
  <=C lr(((norm(d)norm(d)_1)^(1/2)+norm(d)_1))
                         sigma(t_(n-2))^(-1/4)
  <=C sigma(t_(n-2))^(-1/4). $
For the remaining term,
$ norm(B_h (d,d))
      <=C norm(d)^(1/2)norm(d)_1 norm(A_h d)^(1/2)
      <=C(tau^2/h)^2<=C. $
Consequently
$ norm(G_n)^2<=C(1+sigma(t_(n-2))^(-1/2)) quad (n>=3). $ <eq-load-CN>

At the two startup steps, @eq-strong-H1 and the inverse inequality imply
$ norm(G_n)^2
    <=C norm(Y_n)norm(Y_n)_1^2 norm(A_h Y_n)<=C h^(-1), quad n=1,2. $
The contribution of these two loads is bounded because
$ delta/h<=C tau^4/h=C tau^2(tau^2/h)<=C. $
Using @eq-integrable-coefficient for the remaining steps, we obtain
$ sum_(n=1)^N k_n norm(G_n)^2<=C. $ <eq-load-sum>

== Discrete Stokes and time-derivative bounds

Test the velocity equation by $2k_n A_h Q_n$.
Let $J_(1,n)=norm(U^n-U^(n-1))_1^2$ for $n=1,2$ and
$J_(1,n)=0$ otherwise. The result, followed by Young's inequality, is
$ norm(U^n)_1^2-norm(U^(n-1))_1^2+J_(1,n)
       +nu k_n norm(A_h Q_n)^2
    <=C k_n norm(G_n)^2. $ <eq-test-stokes>
Here $abs(Sigma_n)<=C$ follows from the joint energy bound.
Summing @eq-test-stokes and using @eq-load-sum proves the first two sums
in @eq-main-strong.

The equations themselves now imply
$ norm(partial_n U)^2<=C(norm(A_h Q_n)^2+norm(G_n)^2), $
$ abs(partial_n S)^2
    <=C(abs(Sigma_n)^2+norm(G_n)^2norm(Q_n)^2)
    <=C(1+norm(G_n)^2). $
Multiply by $k_n$ and sum to prove the final sum in @eq-main-strong.
This completes the proof of @thm-main.
The Stokes-operator bound for Crank–Nicolson is a bound on $A_h overline(U)^n$;
it has not been replaced by a nodal bound on $A_h U^n$.

= Numerical experiments <sec-numerics>

This section specifies reproducible experiments for the unforced problem on
$Omega=(0,1)^2$, with $nu=gamma=T=1$. The numerical entries and plot panels are
intentionally empty: the configurations below are proposed tests, and no measured
convergence rates or stability outcomes are asserted.

== Spatial discretization and a nonsmooth initial velocity

The default discretization is the continuous Taylor–Hood $P_2$–$P_1$ pair, with
zero velocity boundary values and a mean-zero pressure. Divide the square into
$m times m$ cells of width $ell=1/m$ and split each cell along its southwest–northeast
diagonal. The optional exactly divergence-free comparison uses Scott–Vogelius
$P_2$–$P_1^"disc"$ on the three-way Alfeld split: join the barycenter of each original
triangle to its three vertices. This is the barycentric refinement relevant to
@GuzmanNeilan2018, rather than a six-triangle subdivision.
In both cases, record $h=max_(K in cal(T)_h) "diam"(K)$, not $ell$.
For these prescribed affine meshes, $h=sqrt(2)/m$; the Alfeld split retains the
longest original edges. Use the skew form throughout and initialize with the
$L^2$ projection $U^0=P_h u^0$, $S^0=1$.

Take $beta=7/4$ and define
$ f(x)=[x(1-x)]^beta, quad psi(x,y)=f(x)f(y), quad
  u^0(x,y)=mat(f(x)f'(y); -f'(x)f(y)), $ <eq-numerical-initial>
where $f'(x)=beta[x(1-x)]^(beta-1)(1-2x)$.
This datum belongs to $V ∩ L^infinity (Omega)^2$ but not to $H^2 (Omega)^2$.
Indeed, $f$ and $f'$ are bounded, continuous, and zero at both endpoints.
Near zero, $f''(x)$ has a nonzero leading term proportional to $x^(-1/4)$,
which is square-integrable; the endpoint at one is identical. Thus $f in H^2 (0,1)$
and $u^0 in H_0^1 (Omega)^2$. The two mixed derivatives of $psi$ cancel in
$nabla dot u^0$. On the other hand, $f'''(x)$ has a nonzero leading term
proportional to $x^(-5/4)$. Hence
$partial_(x x) u_2^0=-f'''(x)f(y)$ is not square-integrable on a strip with
$1/4<y<3/4$, proving the asserted failure of $H^2$ regularity.

Use the explicit temporal grid specified in @sec-scheme with exponent
$kappa=1/(1-alpha)$. The default is $kappa=5$ ($alpha=4/5$).
Record the actual largest step $tau=max_n k_n$ for every run.
The planned integers $N$ below count all time steps, including the two Euler–SAV
startup steps. Model parameters, including $gamma$, stay fixed when constructing
references or stopping a run at an intermediate observation time.

== Error definitions and reference validation

For a fixed finite element space, compute a time reference $W_"ref"$ using the
same spatial matrices, convection form, quadrature, and initial projection.
Subdivide every trial interval into $q$ equal subintervals, beginning with
$q=8$, and successively double $q$. Apply the same two-step startup to each
reference grid. All trial nodes are then reference nodes, so no temporal
interpolation is needed. Define
$ E_v^T=norm(U^N-W_"ref" (T)), quad
  E_v^"max"=max_(0<=n<=N) norm(U^n-W_"ref" (t_n)), $ <eq-numerical-time-errors>
$ E_s^"max"=max_(0<=n<=N) abs(S^n-exp(-t_n)). $ <eq-numerical-scalar-error>
The scalar error uses the exact reference. For successive resolutions, calculate
the observed order from the actual largest steps,
$ q_E=ln(E_"coarse"/E_"fine") /
       ln(tau_"coarse"/tau_"fine"). $ <eq-numerical-rate>

Validate each velocity reference by at least two successive refinements: both
changes must be at most $5%$ of the smallest nonzero error reported in that study,
in the same norm and at the same comparison times. This is a numerical resolution
check, not an a priori bound on the unknown reference error. Tighten linear-solver
tolerances independently until the reported errors are unchanged at the required
precision.

On affine triangles, a rule exact for degree six suffices for the polynomial
mass, diffusion, convection, and error integrals used here. The fractional-power
initial datum requires a separate quadrature convergence check. Increase the
quadrature order, or subdivide boundary elements for integration, until the
projected initial value and the reported errors are numerically resolved.
Repeat this check after spatial refinement. In temporal comparisons, use the
identical computed initial vector for trial and reference solutions.

== Temporal order, spatial order, and the effect of grading

*Temporal study.* Keep the Taylor–Hood space fixed at $m=32$, use $kappa=5$, and
take $N=32,64,128,256$. Repeat on $m=64$ and, optionally, with the Scott–Vogelius
space. Comparing each run with its reference in the identical spatial space
isolates temporal error from spatial approximation error. Report both the
final-time error and the maximum over all trial nodes.
As an optional amplitude check, repeat selected temporal and energy runs with
$32u^0$, recomputing its initial projection and all reference solutions.

#result-table(
  (0.7fr, 0.9fr, 1fr, 1.1fr, 0.75fr, 1.1fr, 0.75fr),
  ([$N$], [$tau$], [$E_v^T$], [$E_v^"max"$], [$q_v$], [$E_s^"max"$], [$q_s$]),
  (
    ([32], blank, blank, blank, blank, blank, blank),
    ([64], blank, blank, blank, blank, blank, blank),
    ([128], blank, blank, blank, blank, blank, blank),
    ([256], blank, blank, blank, blank, blank, blank),
  ),
  [Planned temporal convergence study for Taylor–Hood, $m=32$, $kappa=5$.
   Orders $q_v,q_s$ refer to the two maximum errors. All measured entries are blank.],
  [],
) <tab-numerical-time>

*Spatial study.* Use $m=8,16,32,64$ and observe at fixed positive times
$t_*=1/4$ and $t_*=1$. For each mesh, refine time until its temporal uncertainty
is negligible relative to the smallest reported spatial error. Start the spatial
reference at $m_"ref"=128$ and refine it further under the same $5%$ validation
criterion. All computations used for a comparison must end a step exactly at
$t_*$. Integrate differences between finite element functions on a common
refinement of their triangulations. Do not replace the fine function by its nodal
interpolant on the coarse mesh. The reference is a resolved numerical solution,
not an exact solution. With $E_x (t_*)=norm(U_h (t_*)-U_"ref" (t_*))$, compute spatial
orders using the actual diameter ratios $h_"coarse"/h_"fine"$.

#result-table(
  (0.7fr, 0.9fr, 1.25fr, 0.8fr, 1.25fr, 0.8fr),
  ([$m$], [$h$], [$E_x (1/4)$], [$q_x (1/4)$], [$E_x (1)$], [$q_x (1)$]),
  (
    ([8], blank, blank, blank, blank, blank),
    ([16], blank, blank, blank, blank, blank),
    ([32], blank, blank, blank, blank, blank),
    ([64], blank, blank, blank, blank, blank),
  ),
  [Planned spatial convergence study at fixed positive times, with $kappa=5$.
   The column $m$ specifies the underlying square cells; $h$ is the triangle diameter.],
  [],
) <tab-numerical-space>

*Grading study.* On the fixed Taylor–Hood mesh $m=32$, repeat
$N=32,64,128,256$ for $kappa=1,3,5,6$ using independently validated same-space
references. The first choice is a uniform grid. The choices $kappa=1,3$ lie
outside the sufficient grading range $kappa>4$ proved here, and serve as
comparisons. Fit orders against measured $tau$, and inspect maximum-node errors
as well as final-time errors so that the initial layer is not omitted.

#result-table(
  (0.7fr, 0.8fr, 0.95fr, 1.2fr, 1fr, 1.2fr),
  ([$kappa$], [$N$], [$tau$], [$E_v^"max"$], [Fitted $q_v$], [$E_s^"max"$]),
  (
    ([1], [256], blank, blank, blank, blank),
    ([3], [256], blank, blank, blank, blank),
    ([5], [256], blank, blank, blank, blank),
    ([6], [256], blank, blank, blank, blank),
  ),
  [Planned grading comparison. Error columns are reserved for the finest planned
   run; the fitted order uses the full four-level sequence. No results are supplied.],
  [],
) <tab-numerical-grading>

#empty-panel(
  [Reserved log–log panel for maximum-node velocity errors versus measured $tau$
   at $kappa=1,3,5,6$. Curves and reference-slope lines have not been plotted.],
  [], height: 29mm,
) <fig-numerical-grading>

== Energy identities and time-step–mesh coupling

For both finite element families, test the joint energy
$H_n=norm(U^n)^2+abs(S^n)^2$ on $m=16$, with $kappa=1,5$ and
$N=4,8,16,32$. Define the nonnegative step dissipation by
$ D_n=cases(
    norm(U^n-U^(n-1))^2+abs(S^n-S^(n-1))^2
      +2k_n norm(U^n)_1^2+2k_n abs(S^n)^2 & quad 1<=n<=2,
    2k_n norm(overline(U)^n)_1^2+2k_n abs(overline(S)^n)^2 & quad n>=3.
  ) $ <eq-numerical-dissipation>
The identities predict $R_n=H_n-H_(n-1)+D_n=0$ in exact arithmetic for every
positive step size. Record
$ eta_E=max_n abs(R_n)/H_0, quad
  eta_C=abs(H_N+sum_(n=1)^N D_n-H_0)/H_0, quad
  G_+=max_n max(0,H_n-H_(n-1))/H_0. $ <eq-numerical-energy-check>
Use the same assembled convection in the velocity and scalar equations.
Solver and quadrature refinement should accompany any nonzero balance defect.
These checks concern the joint velocity–scalar energy; they do not require the
kinetic energy alone to decrease at every step.

#result-table(
  (0.85fr, 0.65fr, 0.65fr, 0.9fr, 1fr, 1fr, 1fr),
  ([Pair], [$kappa$], [$N$], [$tau$], [$eta_E$], [$eta_C$], [$G_+$]),
  (
    ([TH], [1], [8], blank, blank, blank, blank),
    ([TH], [5], [8], blank, blank, blank, blank),
    ([SV], [1], [8], blank, blank, blank, blank),
    ([SV], [5], [8], blank, blank, blank, blank),
  ),
  [Blank energy diagnostics for selected planned runs at $m=16$.
   TH and SV denote the two finite element pairs. Repeat at the other stated values of $N$.],
  [],
) <tab-numerical-energy>

For the coupling study, use $kappa=5$, $m=16,32,64$, and
$N=4,8,16,32,64$ for each pair. Report
$ R_"ex"=tau^2/h, quad R_"wk"=tau^2/h^(1+epsilon), quad epsilon=1/2. $
The theoretical sufficient conditions require small $R_"ex"$ for exactly
divergence-free spaces or small $R_"wk"$ for the weakly divergence-free result
with this fixed $epsilon$. Their constants are not numerically specified by the
proof. A bounded ratio therefore does not certify that a particular run satisfies
the sufficient smallness threshold. Compare same-space errors and energy
diagnostics across the sweep; convergence observed at larger ratios neither
establishes necessity nor optimality of the conditions.

#result-table(
  (0.75fr, 0.65fr, 0.8fr, 1.1fr, 1.1fr, 1.2fr),
  ([Pair], [$m$], [$tau$], [$R_"ex"$], [$R_"wk"$], [$E_v^"max"$]),
  (
    ([TH], [16], blank, blank, blank, blank),
    ([TH], [32], blank, blank, blank, blank),
    ([TH], [64], blank, blank, blank, blank),
    ([SV], [16], blank, blank, blank, blank),
    ([SV], [32], blank, blank, blank, blank),
    ([SV], [64], blank, blank, blank, blank),
  ),
  [Blank coupling diagnostics for the planned $N=8$, $kappa=5$ slice of the sweep.
   All ratios use the actual largest time step and maximum triangle diameter.],
  [],
) <tab-numerical-coupling>

#empty-panel(
  [Reserved panel for $H_n/H_0$ and $(H_n+sum_(j=1)^n D_j)/H_0$ versus $t_n$
   in selected coarse-step runs. No computed energy traces are shown.],
  [], height: 29mm,
) <fig-numerical-energy>

== Strong-stability diagnostics

For each finite element family, use $kappa=5$, $m=16,32,64$, and $N=4m$.
This gives $tau asymp h$, so that $R_"ex"=O(h)$ and
$R_"wk"=O(h^(1/2))$ for $epsilon=1/2$. Record the four quantities
$ M_1=max_(0<=n<=N) norm(U^n)_1^2, quad
  M_infinity=max_(1<=n<=N) sigma(t_n)^(1/2)norm(U^n)_(L^infinity)^2, $
$ J_t=sum_(n=1)^N k_n norm(partial_n U)^2, quad
  J_A=sum_(n=1)^2 k_n norm(A_h U^n)^2
      +sum_(n=3)^N k_n norm(A_h overline(U)^n)^2. $
The strong-stability theorem predicts bounds independent of refinement once
its sufficient smallness conditions hold. Keep the nodal startup terms and
the midpoint Crank–Nicolson terms in $J_A$ as written.

Evaluate the velocity maximum norm by elementwise polynomial optimization,
including edge and interior extrema of the Euclidean norm. If an approximate
maximum is obtained by sampling, refine the sampling independently until this
diagnostic is resolved; a vertex maximum alone does not define the finite element
$L^infinity$ norm. Compute $A_h v_h$ through the mass-matrix Riesz problem on
$V_h$, namely $(A_h v_h,z_h)=(nabla v_h,nabla z_h)$ for every $z_h in V_h$,
and evaluate its $L^2$ norm with the mass matrix. A mixed implementation must
include the discrete divergence constraint in this solve.

#result-table(
  (0.7fr, 0.6fr, 0.7fr, 0.8fr, 1fr, 1fr, 1fr, 1fr),
  ([Pair], [$m$], [$N$], [$tau$], [$M_1$], [$M_infinity$], [$J_t$], [$J_A$]),
  (
    ([TH], [16], [64], blank, blank, blank, blank, blank),
    ([TH], [32], [128], blank, blank, blank, blank, blank),
    ([TH], [64], [256], blank, blank, blank, blank, blank),
    ([SV], [16], [64], blank, blank, blank, blank, blank),
    ([SV], [32], [128], blank, blank, blank, blank, blank),
    ([SV], [64], [256], blank, blank, blank, blank, blank),
  ),
  [Blank strong-stability diagnostics along the planned $N=4m$, $kappa=5$
   refinement. Every measured norm, sum, and time step is left empty.],
  [],
) <tab-numerical-strong>


= Conclusions <sec-conclusions>

We have proved a conditional second-order error estimate for a graded
Crank–Nicolson finite element method with double extrapolation and an
exponential scalar auxiliary variable. The analysis requires only a solenoidal
$H_0^1$ initial velocity. Two short Euler–SAV steps handle the initial layer,
and integral residuals permit the proof to use two time derivatives with
weights rather than three unweighted derivatives.

The velocity–scalar energy identity is unconditional. The error and strong
stability estimates use a sufficient relation between time and space steps:
$tau^2<=c_*h$ in exactly divergence-free spaces and
$tau^2<=c_epsilon h^(1+epsilon)$ for each fixed
$epsilon in (0,1/2]$ in weakly divergence-free spaces.
The difference arises only in the estimate for the quadratic error term.
The linearized terms are controlled by semidiscrete smoothing with an
integrable initial-layer coefficient.

The resulting error bound is $C(tau^2+h^2 sigma(t_n)^(-1/2))$ in the velocity
$L^2$ norm. The numerical solution also has uniform nodal $H^1$ bounds,
a weighted $L^infinity$ bound, and square-summable discrete time derivatives
and midpoint Stokes images. Removing the sufficient coupling condition,
treating pressure errors with the same low initial regularity, and deriving
an adaptive version with an a posteriori grading criterion are questions for
further analysis. The experimental protocol above is intended to assess the
proved bounds after the blank result fields are completed.

#set heading(numbering: "A.1")
#counter(heading).update((0,))
= Weighted semidiscrete smoothing <sec-appendix>

We prove @lem-smoothing, including the weakly divergence-free case.
Write $A=A_h$, $B=B_h$, $y=w'$, and $eta=w''$ within this appendix.
For each fixed $h$, @eq-semidiscrete is a smooth finite-dimensional ODE.
Its $L^2$ energy identity prevents finite-time blowup, so its solution and
time derivatives exist on $[0,T]$.
All positive-power time-weighted initial boundary terms used below are zero
for this fixed $h$. No uniform bound on the unweighted initial derivatives
is presumed. We show explicitly that the resulting estimates have constants
independent of $h$.

== Basic energy and the first unweighted integral

Testing the semidiscrete equation by $w$ gives
$ 1/2 dif/(dif t) norm(w)^2+nu norm(w)_1^2=0. $ <eq-app-energy>
The strong convection estimate @eq-B-L2 with equal arguments yields
$ norm(B(w,w))<=C norm(w)^(1/2)norm(w)_1 norm(A w)^(1/2). $ <eq-app-convection>
Testing by $A w$ and applying Young's inequality gives, for
$g(t)=norm(w(t))_1^2$,
$ g'(t)+nu norm(A w)^2<=C_nu norm(w)^2g(t)^2. $ <eq-app-H1-diff>
This is an inequality of the form $g'<=f(t)g$ with
$f(t)=C_nu norm(w(t))^2g(t)$.
The integral of $f$ is bounded by @eq-app-energy.
Since $g(0)<=C norm(u^0)_1^2$ by @eq-Ph-stable, Gronwall's inequality first
controls $sup g$. Integrating @eq-app-H1-diff then controls the Stokes term:
$ sup_(0<=t<=T) norm(w(t))_1^2+integral_0^T norm(A w(t))^2 dif t<=C. $ <eq-app-base>
No smallness assumption on the data is used.
The equation, @eq-app-convection, and Cauchy–Schwarz in time now imply
$ integral_0^T norm(y(t))^2 dif t
   <=C integral_0^T lr((norm(A w(t))^2+norm(B(w(t),w(t)))^2)) dif t<=C. $ <eq-app-y-integral>

== The first time derivative

Differentiate once:
$ y'+nu A y+B(w,y)+B(y,w)=0. $ <eq-app-y-equation>
For any $v in V_h$, the skew form and two-dimensional interpolation give
$ abs(b(v,w,v))
   <=C norm(w)_1 norm(v)norm(v)_1
       +C norm(w)_(L^4)norm(v)^(1/2)norm(v)_1^(3/2)
   <=nu/2 norm(v)_1^2+C norm(v)^2. $ <eq-app-linear-energy>
The constant is bounded by @eq-app-base.
This estimate retains the divergence correction in the weakly divergence-free
case. Since $b(w,y,y)=0$, testing @eq-app-y-equation by $y$ gives
$ dif/(dif t)norm(y)^2+nu norm(y)_1^2<=C norm(y)^2. $
Multiply by $t$ and integrate from zero to $t$. The derivative of the weight
produces $integral_0^t norm(y(s))^2 dif s$, which is controlled by
@eq-app-y-integral. Therefore
$ t norm(y(t))^2+integral_0^t s norm(y(s))_1^2 dif s<=C. $ <eq-app-y-L2>

We also need a strong estimate for the linearized operator. For $v in V_h$,
@eq-B-L2, Poincaré's inequality, and @eq-app-base give
$ norm(B(w,v)+B(v,w))
     <=C norm(v)_1^(1/2)norm(A v)^(1/2). $ <eq-app-linear-strong>
In particular, the divergence correction involving $(nabla dot v)w$ is
estimated by $norm(nabla v)_(L^4)norm(w)_(L^4)$; a uniform maximum norm of
$w$ is not used.
Test @eq-app-y-equation by $A y$ and apply Young's inequality:
$ dif/(dif t)norm(y)_1^2+nu norm(A y)^2<=C norm(y)_1^2. $
After multiplication by $t^2$, the weight derivative is
$2t norm(y)_1^2$. Thus @eq-app-y-L2 yields
$ t^2 norm(y(t))_1^2+integral_0^t s^2 norm(A y(s))^2 dif s<=C. $ <eq-app-y-H1>
Finally, @eq-app-y-equation and @eq-app-linear-strong imply
$ norm(eta)^2<=C(norm(A y)^2+norm(y)_1^2). $
Consequently
$ integral_0^T s^2 norm(eta(s))^2 dif s<=C. $ <eq-app-eta-integral>
This estimate supplies the derivative-of-weight term in the next step.

== The second time derivative in the energy norm

Differentiate @eq-app-y-equation:
$ eta'+nu A eta+B(w,eta)+B(eta,w)=-2B(y,y). $ <eq-app-eta-equation>
For a general weakly divergence-free space, Hölder's inequality applied to
the skew form gives
$ norm(B(y,y))_(-1,h)
       <=C(norm(y)_(L^4)norm(y)_1+norm(y)_(L^4)^2). $
Hence
$ norm(B(y,y))_(-1,h)^2
       <=C(norm(y)norm(y)_1^3+norm(y)^2norm(y)_1^2). $ <eq-app-forcing-dual>
The pointwise consequences of @eq-app-y-L2 and @eq-app-y-H1 are
$norm(y(t))<=C t^(-1/2)$ and $norm(y(t))_1<=C t^(-1)$.
They show that
$ t^3 norm(B(y(t),y(t)))_(-1,h)^2<=C(t^(-1/2)+1), $ <eq-app-forcing-weight>
which is integrable at zero.

Testing @eq-app-eta-equation by $eta$, repeat @eq-app-linear-energy with
$nu/4$ in place of $nu/2$, and allocate another $nu/4$ to the forcing term.
This yields
$ dif/(dif t)norm(eta)^2+nu norm(eta)_1^2
       <=C norm(eta)^2+C norm(B(y,y))_(-1,h)^2. $
Multiply by $t^3$ and integrate. The term from differentiating $t^3$ is
$3integral_0^t s^2 norm(eta(s))^2 dif s$ and is bounded by
@eq-app-eta-integral. Also
$integral_0^t s^3 norm(eta(s))^2 dif s
 <=T integral_0^t s^2 norm(eta(s))^2 dif s<=C$.
The weighted forcing is bounded by @eq-app-forcing-weight. Thus
$ t^3 norm(eta(t))^2+integral_0^t s^3 norm(eta(s))_1^2 dif s<=C. $ <eq-app-eta-L2>

== The second time derivative in the $H^1$ norm

From @eq-app-y-equation and @eq-app-linear-strong,
$ nu norm(A y)<=norm(eta)+C norm(y)_1^(1/2)norm(A y)^(1/2). $
Absorbing the last term gives
$ norm(A y(t))<=C(norm(eta(t))+norm(y(t))_1)<=C_T t^(-3/2), $ <eq-app-Ay>
where @eq-app-eta-L2 and @eq-app-y-H1 were used.
The strong convection estimate now implies
$ norm(B(y(t),y(t)))
   <=C norm(y(t))^(1/2)norm(y(t))_1 norm(A y(t))^(1/2)
   <=C_T t^(-2). $ <eq-app-forcing-strong>
Test @eq-app-eta-equation by $A eta$. The linearized terms are controlled
by @eq-app-linear-strong, and the forcing by @eq-app-forcing-strong.
After Young's inequality,
$ dif/(dif t)norm(eta)_1^2+nu norm(A eta)^2
       <=C norm(eta)_1^2+C_T t^(-4). $
Multiply by $t^4$ and integrate.
The weight derivative is controlled by @eq-app-eta-L2, as is the remaining
linear term because $s^4<=T s^3$ on $[0,T]$.
The forcing becomes a bounded constant after multiplication by $t^4$. We obtain
$ t^4 norm(eta(t))_1^2+integral_0^t s^4 norm(A eta(s))^2 dif s<=C. $ <eq-app-eta-H1>
This proves $norm(w''(t))_1<=C_T t^(-2)$.

To finish the remaining Stokes estimate, the original equation and
@eq-app-convection give
$ nu norm(A w)<=norm(y)+C norm(A w)^(1/2). $
Absorption and @eq-app-y-L2 yield
$ norm(A w(t))+norm(w'(t))<=C_T t^(-1/2). $
Together with @eq-app-base, @eq-app-y-H1, and @eq-app-eta-H1, these are the
claims of @lem-smoothing. Replacing $t$ by $sigma(t)=min(1,t)$ only changes
constants on the fixed interval $[0,T]$.
All constants depend on uniform spatial inequalities and the initial $H^1$
norm, not on the possibly large fixed-$h$ values of $w'(0)$ or $w''(0)$.
#h(1fr) $square$

#pagebreak(weak: true)
#bibliography(bytes(bib-data.text), style: "springer-mathphys")

