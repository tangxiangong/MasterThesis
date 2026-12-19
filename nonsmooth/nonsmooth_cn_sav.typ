// Self-contained Typst manuscript. No external packages or bibliography files.
// Compile: typst compile nonsmooth_cn_sav.typ nonsmooth_cn_sav.pdf
// Tested with the Typst 0.15.2 Python package; no LaTeX installation is needed.
// Math: separate scripts from following domain parentheses, e.g. L^infinity (Omega)^2.
// Quotient spaces use 'slash'; '/' is reserved for mathematical fractions.
// Separate a divergence dot from parentheses: 'dot (...)', not the accent 'dot(...)'.
// Fill the optional author metadata and the numerical result cells after running
// the experiments. All numerical entries and plot panels are intentionally blank.
#let paper-title = [Stability and second-order error estimates for a graded Crank–Nicolson SAV finite element method with nonsmooth initial data]
#let authors = ()
#let affiliations = ()
#set document(title: paper-title.text, author: authors)
#set page(
  paper: "a4",
  margin: (top: 23mm, bottom: 23mm, left: 24mm, right: 24mm),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 {
      set text(size: 8.5pt, fill: rgb("#555555"))
      [Graded CN–SAV finite elements with nonsmooth initial data]
      line(length: 100%, stroke: 0.35pt + rgb("#aaaaaa"))
    }
  },
)
// #set text(font: ("Libertinus Serif", "Noto Serif CJK SC"), size: 11pt, lang: "en")
#set par(justify: true, leading: 0.52em, spacing: 0.7em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)
#set math.equation(numbering: "(1)", supplement: [Eq.])
#show math.equation: set block(above: 0.75em, below: 0.75em)
#set figure(gap: 0.65em)
#let statement(name, title: none, body) = figure(
  body,
  kind: "statement",
  supplement: name,
  caption: title,
  numbering: "1",
  placement: none,
)
#show figure.where(kind: "statement"): it => align(left)[#block(
  breakable: true,
  above: 0.8em,
  below: 0.8em,
)[
  #strong[#it.supplement #context counter(figure.where(kind: "statement")).display(it.numbering)#if it.caption != none { [ (#it.caption.body)] }.] #it.body
]]
#let proof(body) = block(breakable: true, above: 0.45em, below: 0.65em)[
  *Proof.* #body #h(1fr) $square$
]
#let unnum(body) = {
  set math.equation(numbering: none)
  body
}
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
    caption: caption,
    kind: table,
    placement: none,
  )
  [#rendered#lab]
}
#let empty-panel(caption, lab, height: 43mm) = {
  let rendered = figure(
    rect(width: 100%, height: height, stroke: 0.45pt + rgb("#aaaaaa"), fill: none),
    caption: caption,
    placement: none,
  )
  [#rendered#lab]
}

#let bib-data = ```yaml
Original2023:
  type: Thesis
  title: "Numerical methods for the 2D incompressible Navier–Stokes–Fokker–Planck equation"
  author: ["唐现功"]
  date: 2023
  note: "Thesis manuscript, Chapter 5; the source title page records a defence date of 25 May 2023."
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
  #set par(justify: false)
  #text(size: 18pt, weight: "bold", hyphenate: false, paper-title)
  #if authors.len() > 0 {
    v(0.8em)
    authors.join(", ")
  }
  #if affiliations.len() > 0 {
    v(0.35em)
    text(size: 10pt, affiliations.join("; "))
  }
]
#v(0.8em)
#block(inset: (left: 8mm, right: 8mm))[
  #align(center)[*Abstract*]
  We analyze a Crank–Nicolson finite element method for the two-dimensional
  Navier–Stokes equations with both convective velocity factors extrapolated
  and an exponential scalar auxiliary variable (SAV). The initial velocity
  belongs to the solenoidal subspace of $H_0^1 (Omega)^2$.
  Two backward Euler–SAV steps precede the Crank–Nicolson steps on a mesh
  graded near zero with exponent $alpha in (3/4,1)$. We prove unique
  solvability and unconditional joint energy stability. For sufficiently
  small time steps, both exactly and weakly divergence-free conforming
  spaces give uniform nodal $H^1$ stability and second-order temporal
  convergence without a relation between the mesh sizes.
  With $sigma(t)=min(1,t)$, the total velocity error in $L^2$ is bounded by
  $C(tau^2 sigma(t_n)^(2alpha-3/2)+h^2 sigma(t_n)^(-1/2))$.
  The proof sums the midpoint error dissipation over successive time
  intervals whose lengths double. This separates the small initial-layer
  error in $L^2$ from a later contribution that is small in $H^1$.
  The same argument controls the quadratic convection error in both spaces.
  A bounded ratio $tau^2/h$ suffices for additional maximum-norm and
  discrete Stokes estimates. We describe a protocol for numerical experiments.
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

For nonsmooth initial data, Hill and Süli established a time-weighted
finite element error estimate @HillSuli2000. We derive the spatial
estimate below under the stated Stokes regularity hypothesis.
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

The principal result is second-order temporal convergence and uniform
nodal $H^1$ stability for both exactly and weakly divergence-free spaces.
We use the exponential SAV and joint error energy of Chapter 5 of the
underlying thesis @Original2023. Averaging the semidiscrete equations
over a time step reduces consistency to second derivative estimates.
The resulting residual has the weight $sigma(t)^(-2)$ near zero.
The grading range $3/4<alpha<1$ permits a localized bound of order
$tau^4 sigma(t_n)^(4alpha-3)$ for the squared error and its accumulated
midpoint dissipation.

This localization is important because Crank–Nicolson controls the average
of consecutive errors, while the explicit convection uses past nodes.
Writing each nodal error as an alternating sum of averages and grouping
these averages by time scale yields a bound in $H^1$. Splitting the sum
at time $2tau$ then gives a higher-order bound on the quadratic error
in the skew convective form. This step works even when the velocity
satisfies the divergence constraint only against the discrete pressures.

@sec-space gives the spatial estimates and @sec-scheme the discrete method.
@sec-main states the results. @sec-consistency estimates the residuals and
@sec-error proves the temporal error theorem. @sec-strong treats additional
norms and @sec-numerics describes the experiments. The weighted smoothing
argument appears in @sec-appendix.

= Functional setting and spatial approximation <sec-space>

== Continuous problem and notation

Let $Omega subset RR^2$ be a bounded polygonal domain for which the Dirichlet
Stokes problem has the regularity estimate
$norm(bold(v))_(H^2)+norm(pi)_(H^1 slash RR)<=C norm(f)$.
We consider the unforced Navier–Stokes equations
$
  cases(
    partial_t bold(v) - nu Delta bold(v) + (bold(v) dot nabla)bold(v) + nabla p = 0 & "in " Omega times (0,T],
    nabla dot bold(v) = 0 & "in " Omega times (0,T],
    bold(v) = 0 & "on " partial Omega times (0,T],
    bold(v)(0)=bold(v)^0 & "in " Omega,
  )
$ <eq-pde>
where $nu>0$ and $T>0$ are fixed. The choice $nu=1$ recovers the
viscosity normalization of the original chapter. Define
$
  bold(X)=H_0^1 (Omega)^2, quad
  Q=L_0^2 (Omega), quad
  dot(bold(X))={bold(v) in bold(X): nabla dot bold(v)=0}.
$ <eq-spaces>
Throughout, $bold(v)^0 in dot(bold(X))$. The subclass $dot(bold(X)) ∩ L^infinity (Omega)^2$
is covered without an additional argument.

We write $(dot,dot)$ for the $L^2$ inner product,
$norm(bold(v))=norm(bold(v))_(L^2)$, and $norm(bold(v))_1=norm(nabla bold(v))$.
Poincaré's inequality makes the latter equivalent to the $H^1$ norm on $bold(X)$.
All constants are independent of the spatial mesh size and the time steps.
They may depend on $Omega,T,nu$, the initial $H^1$ norm, the fixed grading
parameter, and the uniform spatial approximation and time-mesh constants.

For $a,b,c in bold(X)$, set
$
  b(a,b,c)
  =1/2 (( (a dot nabla)b,c)-((a dot nabla)c,b))
  =((a dot nabla)b,c)+1/2 ((nabla dot a)b,c).
$ <eq-trilinear>
Thus $b(a,b,c)=-b(a,c,b)$ and $b(a,b,b)=0$ for every $a in bold(X)$.
If $a$ is exactly divergence-free, this reduces to the ordinary convective form.

== Finite element assumptions

Let $bold(X)_h times Q_h subset bold(X) times Q$ be a fixed-degree conforming mixed finite
element family on shape-regular, quasi-uniform triangulations.
The following properties are imposed uniformly in $h$.

+ *Inverse and inf-sup estimates.* The usual two-dimensional inverse estimates
  hold, and the mixed pair has an inf-sup constant bounded away from zero.
+ *Fortin approximation.* There is a projection $Pi_h:bold(X)->bold(X)_h$ satisfying
  $(nabla dot (Pi_h bold(v)-bold(v)),q_h)=0$ for every $q_h in Q_h$, with
  $
    norm(bold(v)-Pi_h bold(v))+h norm(bold(v)-Pi_h bold(v))_1
    <=C h^s norm(bold(v))_(H^s), quad s=1,2.
  $ <eq-fortin-approx>
+ *Pressure and Stokes approximation.* The pressure space has its standard
  first-order $L^2$ approximation property for $H^1$ pressures. The velocity
  component $R_h (bold(v),pi)$ of the unit-viscosity mixed Stokes projection satisfies
  $
    norm(bold(v)-R_h (bold(v),pi))+h norm(bold(v)-R_h (bold(v),pi))_1
    <=C h^2 (norm(bold(v))_(H^2)+norm(pi)_(H^1 slash RR))
  $ <eq-stokes-approx>
  for solenoidal $bold(v) in H^2 ∩ bold(X)$ and $pi in H^1 slash RR$.
  The pressure requirement can be omitted in the exactly divergence-free
  velocity formulation.

Define
$ dot(bold(X))_h={bold(v)_h in bold(X)_h:(nabla dot bold(v)_h,q_h)=0 " for every " q_h in Q_h}. $ <eq-Vh>
The divergence inclusion of the original chapter,
$ nabla dot bold(X)_h subset Q_h, $ <eq-original-divergence-inclusion>
implies $dot(bold(X))_h subset dot(bold(X))$ by taking
$q_h=nabla dot bold(v)_h$ in the discrete constraint. In both this case
and the weakly divergence-free case we use @eq-trilinear.
The standard Taylor–Hood family is weakly divergence-free under the stated
mesh and projection hypotheses; it should not be treated as exactly
divergence-free. Divergence-free pairs on barycentric refinements provide
examples of the exactly divergence-free setting, subject to the approximation assumptions
above @GuzmanNeilan2018.

Let $bb(P)_h:L^2 (Omega)^2->dot(bold(X))_h$ denote the orthogonal projection and define
$
  (A_h bold(v)_h,bold(w)_h)=(nabla bold(v)_h,nabla bold(w)_h), quad
  (B_h (a_h,b_h),bold(w)_h)=b(a_h,b_h,bold(w)_h).
$ <eq-operators>
Here $B_h$ is the discrete Riesz representation of the original mixed
trilinear form $b$, used to write that same weak formulation as an equation
in $dot(bold(X))_h$. For a weakly divergence-free space it includes the
divergence correction in @eq-trilinear.

The discrete dual norm is
$
  norm(f)_(-1,h)
  =sup_(0!=bold(v)_h in dot(bold(X))_h) abs(lr(⟨f,bold(v)_h⟩))/norm(bold(v)_h)_1.
$ <eq-dual>
In particular, $norm(A_h bold(v)_h)_(-1,h)=norm(bold(v)_h)_1$.
The hypotheses imply
$ norm(bb(P)_h bold(v))_1<=C norm(bold(v))_1, quad bold(v) in dot(bold(X)), $ <eq-Ph-stable>
and
$
  norm(bold(v)_h)_1<=C h^(-1)norm(bold(v)_h), quad
  norm(A_h bold(v)_h)<=C h^(-1)norm(bold(v)_h)_1<=C h^(-2)norm(bold(v)_h).
$ <eq-inverse>
For completeness, @eq-Ph-stable follows by taking a divergence-preserving
first-order approximant $bold(v)_I in dot(bold(X))_h$, using
$norm(bb(P)_h bold(v)-bold(v)_I)<=norm(bold(v)-bold(v)_I)$, and then applying @eq-inverse
and @eq-fortin-approx.

#statement([Lemma], title: [Discrete interpolation and convection estimates])[
  Under the spatial hypotheses, the discrete Sobolev inequalities
  $
    norm(nabla bold(v)_h)_(L^4)
    <=C norm(bold(v)_h)_1^(1/2)norm(A_h bold(v)_h)^(1/2), quad
    norm(bold(v)_h)_(L^infinity)
    <=C norm(bold(v)_h)^(1/2)norm(A_h bold(v)_h)^(1/2)
  $ <eq-discrete-GN>
  hold. Moreover,
  $ norm(B_h (a,b))_(-1,h)<=C norm(a)_1 norm(b)_1, $ <eq-B111>
  $
    norm(B_h (d,x)+B_h (x,d))_(-1,h)
    <=C (norm(x)_(L^infinity)+norm(nabla x)_(L^4))norm(d),
  $ <eq-B-linear>
  and
  $
    norm(B_h (a,b))+norm(B_h (b,a))
    <= C lr(
      (norm(a)^(1/2)norm(a)_1^(1/2)norm(b)_1^(1/2)
        +norm(a)_1 norm(b)^(1/2))
    )norm(A_h b)^(1/2).
  $ <eq-B-L2>
  For any fixed $0<epsilon<1$, set $r=2/(1-epsilon)$. Then
  $
    norm(B_h (a,b))_(-1,h)+norm(B_h (b,a))_(-1,h)
    & <=C_epsilon norm(a)_(L^r)norm(b)_1 \
    & <=C_epsilon norm(a)^(1-epsilon)norm(a)_1^epsilon norm(b)_1.
  $ <eq-B-product>
] <lem-discrete>

#proof[
  We give a variant of the discrete interpolation argument in
  @LMW2021, Lemma 3.2. Solve the unit-viscosity Stokes problem with
  right-hand side $A_h bold(v)_h$ and write $z$ for its velocity.
  Its mixed Stokes projection has velocity $bold(v)_h$ by @eq-operators.
  With $D=norm(A_h bold(v)_h)$, regularity, @eq-stokes-approx and @eq-inverse give
  $
    norm(z)_(H^2)<=C D, quad norm(z-bold(v)_h)_1<=C h D, quad
    norm(z)_1<=norm(bold(v)_h)_1+C h D<=C norm(bold(v)_h)_1.
  $
  Let $P_0$ take elementwise means. It contracts $L^4$, and
  $norm(nabla z-P_0 nabla z)<=C h D$ by the local Poincaré inequality.
  Apply the inverse inequality on each triangle to the polynomial
  $nabla bold(v)_h-P_0 nabla z$. Summing and using continuous interpolation gives
  $
    norm(nabla bold(v)_h)_(L^4)
    & <=norm(nabla z)_(L^4)+C h^(-1/2)norm(nabla bold(v)_h-P_0 nabla z) \
    & <=C norm(z)_1^(1/2)D^(1/2)+C h^(1/2)D
    <=C norm(bold(v)_h)_1^(1/2)D^(1/2).
  $
  For the second inequality, the continuous two-dimensional
  Gagliardo–Nirenberg inequality and the first inequality give
  $
    norm(bold(v)_h)_(L^infinity)
    <=C norm(bold(v)_h)^(1/3)norm(nabla bold(v)_h)_(L^4)^(2/3)
    <=C norm(bold(v)_h)^(1/3)norm(bold(v)_h)_1^(1/3)norm(A_h bold(v)_h)^(1/3).
  $
  Now use $norm(bold(v)_h)_1^2=(A_h bold(v)_h,bold(v)_h)<=norm(A_h bold(v)_h)norm(bold(v)_h)$.
  This proof does not require $L^infinity$ stability of either projection.

  The continuous embeddings $H_0^1->L^4$ and the skew form give @eq-B111.
  For @eq-B-linear, write
  $
    b(d,x,bold(v))
    =1/2 (((d dot nabla)x,bold(v))-((d dot nabla)bold(v),x)).
  $
  Hölder's inequality bounds the two terms by
  $C norm(d)(norm(nabla x)_(L^4)+norm(x)_(L^infinity))norm(bold(v))_1$.
  In the other order, integration by parts gives
  $
    b(x,d,bold(v))=-((x dot nabla)bold(v),d)-1/2 ((nabla dot x)bold(v),d).
  $
  Thus @eq-B-linear holds even with the sum of the two individual norms
  on the left. Both pairing estimates also hold for continuous arguments in
  $bold(X)$ whenever the displayed right-hand sides are finite.
  The strong estimate @eq-B-L2 follows from
  $
    norm(B_h (a,b))+norm(B_h (b,a))
    <=C (norm(a)_(L^4)norm(nabla b)_(L^4)
      +norm(a)_1 norm(b)_(L^infinity))
  $
  and @eq-discrete-GN.

  For @eq-B-product use the same two identities with $d=a$ and $x=b$.
  Set $q=2/epsilon$ so that $1/r+1/2+1/q=1$. Terms differentiated on $b$
  are bounded by $C norm(a)_(L^r) norm(b)_1 norm(bold(v))_(L^q)$, and
  terms differentiated on $bold(v)$ by $C norm(a)_(L^r) norm(b)_(L^q) norm(bold(v))_1$.
  Use $H_0^1 -> L^q$ and two-dimensional interpolation for $norm(a)_(L^r)$.
  Keeping $epsilon>0$ avoids the false endpoint embedding into $L^infinity$.
]

== Semidiscrete solution and initial-layer estimates

Let $bold(v)_h (t) in dot(bold(X))_h$ be the exact solution of the finite element
semidiscretization
$
  partial_t bold(v)_h (t)+nu A_h bold(v)_h (t)
  +B_h (bold(v)_h (t),bold(v)_h (t)) & =0, \
                       bold(v)_h (0) & =bb(P)_h bold(v)^0.
$ <eq-semidiscrete>
Its exact scalar companion, with the original chapter's normalization, is
$ S_h (t)=exp(-t/T). $ <eq-scalar-exact>
Skew symmetry gives $b(bold(v)_h (t),bold(v)_h (t),bold(v)_h (t))=0$.
Consequently, the companion scalar satisfies
$ partial_t S_h (t)=-frac(1, T)S_h (t), quad S_h (0)=1. $

#block(breakable: false)[
  #statement([Lemma], title: [Uniform semidiscrete smoothing])[
    Let $bold(v)^0 in dot(bold(X))$ and $sigma(t)=min(1, t)$. Then
    $
      & sup_(0<=t<=T) norm(bold(v)_h (t))_1 \
      & quad+sup_(0<t<=T) sigma(t)^(1/2)
        lr((norm(A_h bold(v)_h (t))+norm(partial_t bold(v)_h (t))))<=C,
    $ <eq-smoothing-base>
    $
      norm(partial_t bold(v)_h (t))_1<=C sigma(t)^(-1), quad
      norm(partial_(t t) bold(v)_h (t))_1<=C sigma(t)^(-2), quad 0<t<=T.
    $ <eq-smoothing-high>
    The constants are independent of $h$.
  ] <lem-smoothing>
]

These are the standard semidiscrete initial-layer estimates. The two $H^1$
time-derivative bounds are stated, in the unit-viscosity normalization, in
@LMW2021, Lemma 2.2. A weighted energy proof for the skew formulation
on weakly divergence-free spaces is included in @sec-appendix.
In particular, no uniform bound on $partial_t bold(v)_h (0)$ or $A_h bold(v)_h (0)$ is required.

#statement([Lemma], title: [Semidiscrete spatial error])[
  Under the stated spatial approximation and Stokes regularity hypotheses,
  $
    norm(bold(v)(t)-bold(v)_h (t))+h norm(bold(v)(t)-bold(v)_h (t))_1
    <=C h^2 sigma(t)^(-1/2), quad 0<t<=T.
  $ <eq-spatial-error>
] <lem-spatial>

#proof[
  Hill and Süli @HillSuli2000, Theorem 4.5, give this estimate under
  their domain and approximation hypotheses. Their polygonal case assumes
  convexity. We give a direct argument using the Stokes estimate in @sec-space.

  *Continuous bounds.* Write $u=bold(v)$, $U=bold(v)_h$,
  $F=(u dot nabla)u$, and $M(a)=norm(a)_(L^infinity)+norm(nabla a)_(L^4)$.
  On $0<t<=T$ the continuous solution satisfies
  $
    norm(u)_1+t^(1/2) (norm(u)_(H^2)+norm(u_t))
    +t norm(u_t)_1+t^(3/2) norm(u_(t t))<=C.
  $ <eq-continuous-weights>
  Indeed, apply the argument of @sec-appendix through @eq-app-eta-L2 to
  Galerkin approximations in the first Stokes eigenvectors. The initial
  projection contracts the energy norm. The Stokes operator on each span
  is the restriction of the continuous operator, so the usual interpolation
  inequalities and Stokes regularity give @eq-discrete-GN there. Absorption
  in the equation gives the $H^2$ bound as at the end of the appendix.
  The bounds in $L^infinity (0,T;H_0^1)$ and @eq-app-y-integral give
  compactness in $C([0,T];L^2)$ by spatial compactness and equicontinuity.
  Interpolating with the $L^2 (0,T;H^2)$ bound gives strong convergence
  along a subsequence in $L^2 (0,T;H^1)$. This passes the convection term
  against each eigenvector and identifies the initial value. The difference
  energy estimate as in @eq-app-linear-energy gives uniqueness. Weak
  compactness on intervals away from zero gives @eq-continuous-weights
  almost everywhere. For the time integration below one may work on
  any compact positive-time interval. Applying the same spectral argument
  through @eq-app-eta-H1 there bounds $u_t$ in $L^infinity (H^2)$ and
  $u_(t t)$ in $L^infinity (H^1) inter L^2 (H^2)$. The twice differentiated
  equation then gives $u_(t t t) in L^2 (L^2)$ on that interval.
  Consequently $u_(t t)$ is continuous in $L^2$ and $u_t$ is continuous
  in $H^1$. These local assertions also hold across $T$ by taking a
  longer time interval in the unforced problem.

  Hence $M(u)+M(U)<=C t^(-1/4)$ by interpolation and @lem-smoothing.
  Put $g=-u_t-F$, retaining the full force. We have
  $
    norm(g(t))<=C t^(-1/2), quad norm(g'(t))<=C t^(-3/2),
  $
  since $norm(F')<=C M(u) norm(u_t)_1$. Let $K$ be the continuous Stokes
  velocity solution operator with viscosity $nu$ on arbitrary $L^2$ loads,
  and $K_h=(nu A_h)^(-1)bb(P)_h$. In particular $K g=u$.
  Stokes regularity, @eq-stokes-approx and best approximation imply
  $norm(K_h-bb(P)_h K)_(L^2 arrow L^2)<=C h^2$.
  Indeed, if the continuous Stokes solution for a load $g$ is $(u,p)$, then
  $K_h g=R_h (u,p/nu)$. Testing with a discrete solenoidal $w_h$ gives
  $
    nu (nabla K_h g,nabla w_h)=(g,w_h)
    =nu(nabla u,nabla w_h)-(p,nabla dot w_h).
  $
  Thus the comparison retains the pressure for weakly divergence-free spaces.

  *Time integration of the projection error.* Put
  $r=(K_h-bb(P)_h K)g$ and $d=U-bb(P)_h u$. Then
  $
    d'+nu A_h d=nu A_h r+bb(P)_h F-B_h (U,U), quad d(0)=0, \
    norm(r(t))+t norm(r'(t))<=C h^2 t^(-1/2).
  $
  The derivative bound gives a locally absolutely continuous representative
  of $g$ on $(0,T]$. Hence $u=K g$ is continuous in $H^2$ there, and
  $r$ is continuous in $L^2$. In particular $F'$ and $g'$ are continuous
  in $L^2$ at positive times by the product estimate above.
  Write $E_h (s)=exp(-nu s A_h)$. In the mild formula for $d$, integrate
  the term containing $r$ by parts on the second half only,
  $
    & integral_0^t nu A_h E_h (t-s) r(s) dif s \
    & quad = integral_0^(t/2) nu A_h E_h (t-s) r(s) dif s
      +r(t)-E_h (t/2) r(t/2)-integral_(t/2)^t E_h (t-s) r'(s) dif s.
  $
  Its norm is at most
  $C h^2 (t^(-1) integral_0^(t/2) s^(-1/2) dif s+t^(-1/2)
  +integral_(t/2)^t s^(-3/2) dif s)<=C h^2 t^(-1/2)$,
  using $norm(nu A_h E_h (s))<=C/s$.

  *Nonlinear term.* Write $e=U-u$. The force difference paired with
  $w_h$ equals $-b(e,u,w_h)-b(U,e,w_h)$. The individual bounds in the
  proof of @eq-B-linear give a dual norm at most $C t^(-1/4)norm(e)$.
  Since $norm(E_h (s)z)<=C s^(-1/2)norm(z)_(-1,h)$ by spectral calculus,
  adding $norm(u-bb(P)_h u)<=C h^2 t^(-1/2)$ gives
  $
    norm(e(t))<=C h^2 t^(-1/2)
    +C integral_0^t (t-s)^(-1/2)s^(-1/4)norm(e(s)) dif s.
  $
  For $Z(t)=sup_(0<s<=t) s^(1/2)norm(e(s))$, scaling the integral to
  $(0,1)$ gives $Z(t)<=C h^2+C t^(1/4) Z(t)$ because
  $integral_0^1 (1-r)^(-1/2)r^(-3/4) dif r$ is finite.
  Absorb the last term up to a fixed $t_*>0$. For $t>=t_*$ the integral
  over $(0,t_*)$ is $O(h^2)$, and $s^(-1/4)$ is bounded on the rest.
  Iterating once convolves $s^(-1/2)$ with itself, giving the constant
  $pi$. Gronwall's inequality now yields $Z(T)<=C h^2$.
  Finally apply @eq-inverse to $U-Pi_h u$ and @eq-fortin-approx to
  $Pi_h u-u$ to obtain the gradient estimate.
]

= The graded CN–SAV method <sec-scheme>

== Time mesh and extrapolation

Let $0=t_0<t_1<dots<t_N=T$, $tau_n=t_n-t_(n-1)$, and
$tau=max_(1<=n<=N) tau_n$. Fix
$ alpha in (3/4,1), quad kappa=1/(1-alpha)>4. $ <eq-alpha>
We use meshes satisfying
$
  tau_1=tau_2=delta asymp T(tau/T)^kappa, quad
  tau_n asymp tau(t_(n-1)/T)^alpha quad (n>=3),
$ <eq-grading>
with uniformly bounded adjacent step ratios and
$t_n asymp t_(n-1) asymp t_(n-2)$ for $n>=3$.
Here and below, $a asymp b$ means two-sided inequalities with positive constants
independent of $N$. These conditions also bound the reciprocal step
ratios. For $n>=4$ use @eq-grading and node comparability, and for
$n=3$ use $tau delta^alpha asymp delta$.

For implementation, an explicit mesh with these properties is
$ a_n=1+(n-2)/kappa, quad D_N=1+a_N^kappa, quad delta=T/D_N, $
$
  t_0=0, quad t_1=delta, quad
  t_n=delta(1+a_n^kappa) quad (2<=n<=N).
$ <eq-explicit-grid>
It reaches $T$ exactly and has $tau_1=tau_2=delta$; no terminal step is truncated.
The mean value theorem gives $tau_n=delta xi_n^(kappa-1)$ with
$xi_n in (a_(n-1),a_n)$ for $n>=3$.
The third step has ratio $tau_3/tau_2=(1+1/kappa)^kappa-1 in (1,exp(1)-1)$.
For $n>=4$, compare the integrals of $x^(kappa-1)$ over two consecutive
intervals of length $1/kappa$ translated onto each other. The pointwise
ratio $(1+1/(kappa x))^(kappa-1)$ lies between $1$ and $exp(1)$ for $x>=1$,
so $1<=tau_n/tau_(n-1)<exp(1)$.
Writing $tau_*=T D_N^(-1/kappa)$ shows
$tau_n asymp tau_*(t_(n-1)/T)^alpha$ and
$tau asymp tau_* asymp T/N$, which proves @eq-grading.
The constants may depend on $kappa$.

For any sequence $q^n$, define
$
  overline(partial)_tau q^n=(q^n-q^(n-1))/tau_n, quad
  overline(q)^n=(q^n+q^(n-1))/2,
$
$
  r_n=tau_n/tau_(n-1), quad overline(t)_n=(t_n+t_(n-1))/2, quad
  tilde(q)^n=(1+r_n/2)q^(n-1)-(r_n/2)q^(n-2) quad (n>=3).
$ <eq-time-notation>
Exact semidiscrete samples retain their time arguments. In particular,
$
  overline(partial)_tau bold(v)_h (t_n)
  =(bold(v)_h (t_n)-bold(v)_h (t_(n-1)))/tau_n, \
  overline(bold(v))_h (t_n)
  =(bold(v)_h (t_n)+bold(v)_h (t_(n-1)))/2, \
  tilde(bold(v))_h (t_n)
  =(1+r_n/2)bold(v)_h (t_(n-1))-(r_n/2)bold(v)_h (t_(n-2)).
$
The same convention defines $overline(S)_h (t_n)$ and
$overline(partial)_tau S_h (t_n)$ from $S_h (t)$.
For use in the implementation and proofs, set
$beta_n=1/exp(-t_n/T)$ for $n=1,2$ and
$beta_n=1/exp(-overline(t)_n/T)$ for $n>=3$.

== Two startup steps and the Crank–Nicolson steps

Initialize $bold(v)_h^0=bb(P)_h bold(v)^0$ and $S_h^0=1$.
The first two steps are backward Euler–SAV steps:
$
  cases(
    overline(partial)_tau bold(v)_h^n+nu A_h bold(v)_h^n+frac(S_h^n, exp(-t_n/T)) B_h (bold(v)_h^(n-1),bold(v)_h^(n-1))=0,
    overline(partial)_tau S_h^n+S_h^n/T=frac(b(bold(v)_h^(n-1),bold(v)_h^(n-1),bold(v)_h^n), exp(-t_n/T)),
  ) quad n=1,2.
$ <eq-startup>
For $n>=3$, use
$
  cases(
    overline(partial)_tau bold(v)_h^n+nu A_h overline(bold(v))_h^n
    +frac(overline(S)_h^n, exp(-overline(t)_n/T)) B_h (tilde(bold(v))_h^n,tilde(bold(v))_h^n)=0,
    overline(partial)_tau S_h^n+overline(S)_h^n/T
    =frac(b(tilde(bold(v))_h^n,tilde(bold(v))_h^n,overline(bold(v))_h^n), exp(-overline(t)_n/T)).
  )
$ <eq-CN>
Both equations are solved together. Because all arguments of $B_h$ are already
known, this is a linear system for $(bold(v)_h^n,S_h^n)$.
For general mixed spaces, every occurrence of $b$ is the same skew form
@eq-trilinear.

#statement([Proposition], title: [Solvability and unconditional joint energy stability])[
  The method has a unique solution for every positive time step and every $h>0$.
  Let $E^n=norm(bold(v)_h^n)^2+abs(S_h^n)^2$. At the startup steps,
  $
    E^n-E^(n-1)
    +norm(bold(v)_h^n-bold(v)_h^(n-1))^2+abs(S_h^n-S_h^(n-1))^2 \
    +2nu tau_n norm(bold(v)_h^n)_1^2+(2tau_n)/T abs(S_h^n)^2=0.
  $ <eq-energy-BE>
  At the Crank–Nicolson steps,
  $
    E^n-E^(n-1)
    +2nu tau_n norm(overline(bold(v))_h^n)_1^2
    +(2tau_n)/T abs(overline(S)_h^n)^2=0.
  $ <eq-energy-CN>
  In particular, $E^n<=E^0$, without a step-ratio or mesh condition.
] <prop-energy>

#proof[
  Test the velocity equation by $2tau_n bold(v)_h^n$ and the scalar equation by
  $2tau_n S_h^n$ at a startup step, and add. The two nonlinear terms cancel.
  The identity $2(a-b,a)=norm(a)^2-norm(b)^2+norm(a-b)^2$
  gives @eq-energy-BE. At a Crank–Nicolson step use
  $2tau_n overline(bold(v))_h^n$ and $2tau_n overline(S)_h^n$ instead; then
  $2(a-b,(a+b)/2)=norm(a)^2-norm(b)^2$ gives @eq-energy-CN.

  For uniqueness, subtract two solutions with the same history. If their endpoint
  differences are $(W,Z)$, the same cancellation yields
  $ tau_n^(-1) (norm(W)^2+Z^2)+theta nu norm(W)_1^2+(theta/T) Z^2=0, $
  where $theta=1$ for startup and $theta=1/2$ for Crank–Nicolson.
  Hence $W=0$ and $Z=0$. The finite-dimensional square linear system is therefore
  invertible, which also proves existence.
]

== An implementation with two Stokes solves

The following elimination formula specifies the algorithm without a nonlinear
iteration. In either type of step, let $theta$ have the value used above and set
$
  Q_n=theta bold(v)_h^n+(1-theta)bold(v)_h^(n-1), quad
  Sigma_n=theta S_h^n+(1-theta)S_h^(n-1).
$
Take $Y_n=bold(v)_h^(n-1)$ at startup and $Y_n=tilde(bold(v))_h^n$ afterwards, and put
$G_n=B_h (Y_n,Y_n)$. With
$
  L_n=I+theta tau_n nu A_h, quad
  a=L_n^(-1) bold(v)_h^(n-1), quad d=L_n^(-1) G_n,
$
the scalar and velocity are
$
  Sigma_n=
  (S_h^(n-1)+theta tau_n beta_n (G_n,a)) /
  (1+theta tau_n/T+(theta tau_n beta_n)^2 (G_n,d)), quad
  Q_n=a-theta tau_n beta_n Sigma_n d.
$ <eq-elimination>
Recover $bold(v)_h^n=(Q_n-(1-theta)bold(v)_h^(n-1))/theta$ and
$S_h^n=(Sigma_n-(1-theta)S_h^(n-1))/theta$.
Since $(G_n,L_n^(-1) G_n)>=0$, the denominator is at least
$1+theta tau_n/T>0$.
The two applications of $L_n^(-1)$ are mixed Stokes solves with the same matrix
within a step. The matrix generally changes when $tau_n$ changes.
The expressions involving $G_n$ can be assembled as trilinear forms, without
forming its Riesz representation explicitly.

= Main error and stability results <sec-main>

Define the temporal errors, including the scalar error, by
$
  bold(e)_(bold(v))^n=bold(v)_h (t_n)-bold(v)_h^n, quad e_S^n=S_h (t_n)-S_h^n, \
  cal(E)^n=norm(bold(e)_(bold(v))^n)^2+abs(e_S^n)^2.
$ <eq-error-def>
In particular, $bold(e)_(bold(v))^0=0$ and $e_S^0=0$.

#statement([Theorem], title: [Temporal error and nodal stability without mesh coupling])[
  Assume the spatial hypotheses of @sec-space, $bold(v)^0 in dot(bold(X))$,
  and @eq-alpha–@eq-grading with the stated step ratios and node comparability.
  Both exactly and weakly divergence-free spaces are allowed.
  There exist constants $tau_0>0$ and $C>0$, depending only on the fixed data
  and the approximation and grading constants, such that, for
  $0<tau<=tau_0$ and every admissible spatial mesh,
  $
    max_(0<=n<=N) norm(bold(v)_h^n)_1<=C, quad
    sum_(n=3)^N tau_n norm(tilde(bold(v))_h^n)_1^2<=C.
  $ <uc-nodal-stability>
  For each $1<=m<=N$ define the error dissipation
  $
    cal(D)_m & =sum_(n=1)^(min(2,m)) tau_n
      lr((nu norm(bold(e)_(bold(v))^n)_1^2+frac(1, T)abs(e_S^n)^2)) \
    & quad +sum_(n=3)^m tau_n
      lr((nu norm(overline(bold(e))_(bold(v))^n)_1^2
          +frac(1, T)abs(overline(e)_S^n)^2)).
  $ <uc-dissipation>
  Empty sums are zero. The localized estimate is
  $
    max_(0<=j<=m) cal(E)^j+cal(D)_m<=C tau^4 sigma(t_m)^(4alpha-3).
  $ <uc-local-error>
  Consequently, at each positive-time node $1<=n<=N$,
  $
    & norm(bold(v) (t_n)-bold(v)_h^n)
      <=C h^2 sigma(t_n)^(-1/2)
      +C tau^2 sigma(t_n)^(2alpha-3/2), \
    & abs(exp(-t_n/T)-S_h^n)
      <=C tau^2 sigma(t_n)^(2alpha-3/2).
  $ <uc-total-error>
  The time differences also satisfy
  $
    max_(1<=n<=N) lr(
      (norm(overline(partial)_tau bold(v)_h^n)_(-1,h)
        +abs(overline(partial)_tau S_h^n))
    )<=C.
  $ <uc-time-stability>
  No relation between $tau$ and $h$ is required.
] <thm-original>

#statement([Theorem], title: [Additional strong estimates])[
  Under the hypotheses and time-step threshold of @thm-original, fix $K>0$
  and assume
  $ tau^2/h<=K. $ <eq-coupling>
  For either family, with a constant that may also depend on $K$, we have
  $
    max_(0<=n<=N) (norm(bold(v)_h^n)_1^2+abs(S_h^n)^2) \
    +max_(1<=n<=N) sigma(t_n)^(1/2) norm(bold(v)_h^n)_(L^infinity)^2<=C,
  $ <eq-main-nodes>
  $
    sum_(n=1)^2 tau_n norm(A_h bold(v)_h^n)^2
    +sum_(n=3)^N tau_n norm(A_h overline(bold(v))_h^n)^2 \
    +sum_(n=1)^N tau_n (norm(overline(partial)_tau bold(v)_h^n)^2+abs(overline(partial)_tau S_h^n)^2)<=C.
  $ <eq-main-strong>
] <thm-main>

The sufficient bound @eq-coupling enters only in @sec-strong.
The Stokes estimate uses the startup nodes and the Crank–Nicolson averages.
@sec-history-error gives separate bounds in terms of the computed velocities.

= Consistency by averaging in time <sec-consistency>

Use the same stage notation for both types of steps.

#block(breakable: false)[
  #figure(
    table(
      columns: (1fr, 1fr, 1.3fr),
      align: center + horizon,
      inset: (x: 5pt, y: 5pt),
      stroke: none,
      table.hline(stroke: 0.6pt),
      table.header([Quantity], [Startup, $n=1,2$], [Crank–Nicolson, $n>=3$]),
      table.hline(stroke: 0.4pt),
      [$X_n$], [$bold(v)_h (t_(n-1))$], [$tilde(bold(v))_h (t_n)$],
      [$Y_n$], [$bold(v)_h^(n-1)$], [$tilde(bold(v))_h^n$],
      [$q_n$, $Q_n$], [$bold(v)_h (t_n)$, $bold(v)_h^n$], [$overline(bold(v))_h (t_n)$, $overline(bold(v))_h^n$],
      [$zeta_n$, $Sigma_n$], [$S_h (t_n)$, $S_h^n$], [$overline(S)_h (t_n)$, $overline(S)_h^n$],
      [$bold(e)_(bold(v))^(n,*)$, $e_S^(n,*)$],
      [$bold(e)_(bold(v))^n$, $e_S^n$],
      [$overline(bold(e))_(bold(v))^n$, $overline(e)_S^n$],
      table.hline(stroke: 0.6pt),
    ),
    caption: [Unified notation for the two types of steps.],
    kind: table,
    placement: none,
  ) <tab-error-notation>
]

Thus $bold(e)_(bold(v))^(n,*)=q_n-Q_n$ and
$e_S^(n,*)=zeta_n-Sigma_n$.
Write $u(t)=bold(v)_h (t)$, $s(t)=S_h (t)$ and $F(t)=B_h (u(t),u(t))$ in this section.
Denote the integral average of $w$ over a step by
$ I_n w=frac(1,tau_n) integral_(t_(n-1))^(t_n) w(t) dif t. $
Substituting the exact samples into the two numerical equations, with both
coupling terms on the left, defines the defects $R_(bold(v))^n,R_S^n$.
Since the difference quotient is the integral average of the derivative,
@eq-semidiscrete and $s'=-s/T$ give the exact identities
$
  R_(bold(v))^n & =nu A_h (q_n-I_n u)+beta_n zeta_n B_h (X_n,X_n)-I_n F, \
          R_S^n & =(zeta_n-I_n s)/T-beta_n b(X_n,X_n,q_n-X_n).
$ <eq-averaged-residual>
The second identity uses $b(X_n,X_n,X_n)=0$. At startup $beta_n zeta_n=1$.
At the later steps the average of the exact scalar differs from its
midpoint value, giving
$ beta_n zeta_n=cosh(tau_n/(2T)), quad n>=3. $ <eq-scalar-factor>

#statement([Lemma], title: [Localized residual bounds])[
  For $tau<=min(1,T)$ put $rho_n^2=norm(R_(bold(v))^n)_(-1,h)^2+abs(R_S^n)^2$. Then
  $
    rho_n<=C quad (n=1,2), quad
    rho_n<=C tau_n^2 sigma(t_(n-2))^(-2) quad (n>=3),
  $ <eq-residual-point>
  and for each $1<=m<=N$,
  $
    sum_(n=1)^m tau_n rho_n^2 <= C tau^4 sigma(t_m)^(4alpha-3).
  $ <eq-residual-local-sum>
] <lem-residual>
#proof[
  At startup every term in @eq-averaged-residual is bounded in its
  indicated norm by @lem-smoothing, @eq-B111 and $norm(A_h w)_(-1,h)=norm(w)_1$.
  This uses no time derivative at zero.

  For $n>=3$ let $c=overline(t)_n$ and $J=[t_(n-2),t_n]$.
  The endpoint average, the extrapolate and $I_n$ each reproduce
  $w(c)$ for affine functions of time. For any of these three operations $P$,
  Taylor's formula with integral remainder gives
  $
    norm(P w-w(c))<=C tau_n^2 sup_(t in J) norm(w''(t)).
  $ <eq-affine-remainder>
  Indeed, apply $P$ to $integral_c^t (t-r)w''(r) dif r$.
  Its coefficients have bounded absolute sum (or total mass) and
  $abs(t-c)<=C tau_n$ on $J$ by the step ratios. The argument holds
  in any of the norms used below.

  With $a=sigma(t_(n-2))$, @lem-smoothing bounds
  $norm(u'')_1<=C a^(-2)$ on $J$. The same weight holds for the force,
  $
    norm(F'')_(-1,h)<=C(norm(u'')_1 norm(u)_1+norm(u')_1^2)<=C a^(-2),
  $
  by bilinearity and @eq-B111. Thus $q_n,X_n,I_n u$ are each within
  $C tau_n^2 a^(-2)$ of $u(c)$ in $H^1$, and $I_n F$ is within the same
  distance of $F(c)$ in the dual norm. Expanding
  $B_h (X_n,X_n)-F(c)$ and using the bounded $H^1$ norms gives the same
  estimate. Finally, $abs(beta_n zeta_n-1)+abs(zeta_n-I_n s)<=C tau_n^2$
  by @eq-scalar-factor and smoothness of $s$. Substitution into
  @eq-averaged-residual proves @eq-residual-point.

  Set $p=4alpha-3 in (0,1)$. By grading and node comparability,
  $
    sum_(n=3)^m tau_n rho_n^2
    & <=C tau^4 sum_(n=3)^m tau_n sigma(t_(n-2))^(p-1) \
    & <=C tau^4 integral_0^(t_m) sigma(t)^(p-1) dif t
    <=C tau^4 sigma(t_m)^p.
  $ <eq-residual-integral>
  The two startup contributions are at most $C delta$. For $tau<=1$,
  $delta asymp tau^4 delta^p<=C tau^4 sigma(t_m)^p$ since
  $kappa(1-p)=4$. This also covers $m=1,2$.
]

At $m=N$ this gives
$ sum_(n=1)^N tau_n rho_n^2<=C tau^4. $ <eq-residual-sum>
The pointwise estimate also gives the unweighted bound
$ sum_(n=3)^N rho_n<=C tau integral_(t_2)^T sigma(t)^(alpha-2) dif t
  <=C tau(1+delta^(alpha-1))<=C, $
using $delta^(1-alpha) asymp tau$.

= The joint velocity–scalar error estimate <sec-error>

== Error identity and cancellation

With the notation of @tab-error-notation, set
$
  d_n=X_n-Y_n, quad
  D_n=B_h (X_n,X_n)-B_h (Y_n,Y_n).
$ <eq-nonlinear-difference>
Subtracting the numerical equations from the exact residual equations gives
$
  & overline(partial)_tau bold(e)_(bold(v))^n+nu A_h bold(e)_(bold(v))^(n,*) \
  & quad =R_(bold(v))^n-beta_n zeta_n D_n-beta_n e_S^(n,*) B_h (Y_n,Y_n),
$ <eq-error-velocity>
$
  & overline(partial)_tau e_S^n+frac(1, T) e_S^(n,*) \
  & quad =R_S^n+beta_n lr(⟨D_n,q_n⟩)
    +beta_n lr(⟨B_h (Y_n,Y_n),bold(e)_(bold(v))^(n,*)⟩).
$ <eq-error-scalar>
The decomposition in the velocity equation deliberately retains the exact
scalar $zeta_n$ in front of $D_n$.

Let $J_n=norm(bold(e)_(bold(v))^n-bold(e)_(bold(v))^(n-1))^2+abs(e_S^n-e_S^(n-1))^2$ at startup and
$J_n=0$ afterwards. Testing @eq-error-velocity by $2tau_n bold(e)_(bold(v))^(n,*)$ and
@eq-error-scalar by $2tau_n e_S^(n,*)$ yields
$
  & cal(E)^n-cal(E)^(n-1)+J_n \
  & quad +2nu tau_n norm(bold(e)_(bold(v))^(n,*))_1^2
    +frac(2tau_n, T) abs(e_S^(n,*))^2 \
  & quad =2tau_n lr((lr(⟨R_(bold(v))^n,bold(e)_(bold(v))^(n,*)⟩)+R_S^n e_S^(n,*))) \
  & quad quad -2tau_n beta_n zeta_n lr(⟨D_n,bold(e)_(bold(v))^(n,*)⟩)
    +2tau_n beta_n e_S^(n,*) lr(⟨D_n,q_n⟩).
$ <eq-joint-identity>
The terms containing $e_S^(n,*) B_h (Y_n,Y_n)$ cancel exactly.
Since $norm(q_n)_1<=C$, $abs(zeta_n)<=1$, and $beta_n<=exp(1)$,
Young's inequality, with the positive scalar damping $1/T$, gives
$
  & cal(E)^n-cal(E)^(n-1)+J_n
    +nu tau_n norm(bold(e)_(bold(v))^(n,*))_1^2+frac(tau_n, T) abs(e_S^(n,*))^2 \
  & quad <=C tau_n lr((rho_n^2+norm(D_n)_(-1,h)^2)).
$ <eq-joint-inequality>
The constant depends on fixed $nu$ and $T$, but not on the numerical
velocity. This identity is the reason to estimate the two errors jointly.

== The two startup errors

At the first step $d_1=0$ and $D_1=0$. Hence
$ cal(E)^1+delta nu norm(bold(e)_(bold(v))^1)_1^2+frac(delta, T) abs(e_S^1)^2<=C delta. $
It follows both that $cal(E)^1<=C delta$ and that $norm(bold(e)_(bold(v))^1)_1<=C$.
Consequently $norm(bold(v)_h^1)_1<=C$.
At the second step,
$ D_2=B_h (bold(e)_(bold(v))^1,bold(v)_h (t_1))+B_h (bold(v)_h^1,bold(e)_(bold(v))^1), $
so @eq-B111 gives $norm(D_2)_(-1,h)<=C$ without an inverse estimate.
Summing @eq-joint-inequality for the first two steps therefore yields
$
  cal(E)^1+cal(E)^2
  +sum_(n=1)^2 tau_n (nu norm(bold(e)_(bold(v))^n)_1^2+frac(1, T) abs(e_S^n)^2)
  <=C delta<=C tau^4.
$ <eq-startup-errors>
The individual $L^2$ error is controlled here by $C delta^(1/2)$.
An $O(delta)$ error bound is neither used nor needed.

== A localized energy estimate

For brevity let $e_j=bold(e)_(bold(v))^j$, $overline(e)_j=(e_j+e_(j-1))/2$,
$p=4alpha-3$ and $mu=p/2$. Recall the cumulative dissipation @uc-dissipation.
We will use the following observation twice. If
$
  norm(D_n)_(-1,h)^2<=a_n (cal(E)^(n-1)+cal(E)^(n-2))+b_n,
  quad 3<=n<=m,
$ <eq-D-majorant>
with $a_n,b_n>=0$, then for $2<=j<=m$,
$
  max_(0<=i<=j) cal(E)^i+cal(D)_j
  <=C exp(C sum_(n=3)^j tau_n a_n)
    lr((tau^4 sigma(t_j)^p+sum_(n=3)^j tau_n b_n)).
$ <eq-prefix-energy>
Indeed, take $Z_j=max_(0<=i<=j) (cal(E)^i+cal(D)_i)$ with $cal(D)_0=0$.
Adding the past dissipation to @eq-joint-inequality gives
$
  Z_j<=(1+C tau_j a_j) Z_(j-1)+C tau_j (rho_j^2+b_j)
  quad (3<=j<=m).
$
Iterate this estimate, use $1+x<=exp(x)$, $Z_2<=C delta$ from
@eq-startup-errors and @eq-residual-local-sum, and bound the left side
of @eq-prefix-energy by $2 Z_j$. The coefficients multiply only past errors.

For $n>=3$, bilinearity gives
$
  D_n=B_h (d_n,X_n)+B_h (X_n,d_n)-B_h (d_n,d_n).
$ <eq-D-split>
By @lem-smoothing, @eq-discrete-GN and the bounded step ratios,
$
  norm(X_n)_1<=C, quad M(X_n)<=C sigma(t_(n-2))^(-1/4), \
  norm(d_n)^2<=C (cal(E)^(n-1)+cal(E)^(n-2)),
$ <eq-X-d>
where $M(a)=norm(a)_(L^infinity)+norm(nabla a)_(L^4)$.
The first two terms in @eq-D-split are covered by @eq-B-linear.
To treat the last term, suppose for the moment that
$
  norm(B_h (d_n,d_n))_(-1,h)<=tau^2, quad 3<=n<=m.
$ <eq-quadratic-induction>
This assumption is empty for $m=2$. Then @eq-D-majorant holds with
$a_n=C sigma(t_(n-2))^(-1/2)$ and $b_n=2 tau^4$. Since
$
  sum_(n=3)^N tau_n sigma(t_(n-2))^(-1/2)
  <=C integral_0^T sigma(t)^(-1/2) dif t<=C
$ <eq-integrable-coefficient>
and $t_j<=C_T sigma(t_j)^p$, @eq-prefix-energy yields
$
  max_(0<=i<=j) cal(E)^i+cal(D)_j<=C tau^4 sigma(t_j)^p,
  quad 1<=j<=m.
$ <eq-localized-induction>
The first step follows from @eq-startup-errors. This bound has a constant
independent of $m$ and of both discretization parameters.

== From midpoint dissipation to nodal errors <sec-nodal-closure>

#proof[
  We complete the proof of @thm-original by showing that
  @eq-localized-induction implies @eq-quadratic-induction at the next step.
  Let $tau<=min(1,T)$. Since $tau$ is the largest step, both startup
  nodes lie in $[0,2tau]$.

  *Summing the midpoint errors.* For $s>=t_2$ consider
  $I_s={n:3<=n<=m, s<t_n<=2s}$. On a nonempty such block,
  $tau_n>=c tau s^alpha$ and $sum_(n in I_s) tau_n<=2s$.
  Applying @eq-localized-induction at the last index in the block gives
  $
    sum_(n in I_s) tau_n norm(overline(e)_n)_1^2<=C tau^4 s^p, quad
    sum_(n in I_s) tau_n^(-1)<=C tau^(-2)s^(1-2alpha).
  $
  Cauchy–Schwarz now gives
  $
    sum_(n in I_s) norm(overline(e)_n)_1<=C tau s^((p+1-2alpha)/2)
      =C tau s^(alpha-1).
  $
  Sum over $I_s,I_(2s),I_(4s),dots$. Since $alpha<1$, the geometric
  series converges and
  $
    sum_(3<=n<=m, t_n>s) norm(overline(e)_n)_1<=C tau s^(alpha-1).
  $ <eq-midpoint-tail>
  At $s=t_2$ the right side is bounded because $delta^(1-alpha) asymp tau$.
  Starting with $norm(e_2)_1<=C$ from @eq-startup-errors and using
  $e_j=2 overline(e)_j-e_(j-1)$, we obtain $max_(0<=j<=m)norm(e_j)_1<=C$.

  *Separating the initial layer.* For each $j<=m$, take the last index
  $ell<=j$ with $t_ell<=2tau$. Write
  $
    e_j=u_j+w_j, quad u_j=(-1)^(j-ell)e_ell, quad
    w_j=2 sum_(i=ell+1)^j (-1)^(j-i)overline(e)_i.
  $ <eq-node-split>
  When $t_j<=2tau$, $w_j=0$. Otherwise $ell>=2$, so the alternating sum
  uses only Crank–Nicolson averages. By @eq-localized-induction and
  @eq-midpoint-tail at $s=2tau$,
  $
    norm(u_j)<=C tau^(2+mu), & quad norm(u_j)_1<=C, \
    norm(w_j)<=C tau^2, & quad norm(w_j)_1<=C tau^alpha.
  $ <eq-two-errors>
  Here the $L^2$ estimate for $w_j$ follows from $w_j=e_j-u_j$.
  Thus the part that may oscillate with alternating signs is small in
  $L^2$, while the remaining part is small also in $H^1$.

  *The quadratic term.* If $m<N$, extrapolate @eq-node-split at
  $m+1$ to get $d_(m+1)=a+b$, where $a$ and $b$ obey the respective
  bounds in @eq-two-errors by the bounded extrapolation coefficients.
  Apply @eq-B-product with $a$ in the $L^r$ norm to all three terms
  containing $a$, including $B_h (b,a)$. Apply it with both arguments
  equal to $b$ for the last term. For $epsilon=mu/4$ this gives
  $
    norm(B_h (a+b,a+b))_(-1,h)
    & <=C_epsilon norm(a)^(1-epsilon)norm(a)_1^epsilon
       (norm(a)_1+norm(b)_1) \
    & quad +C_epsilon norm(b)^(1-epsilon)norm(b)_1^(1+epsilon) \
    & <=C_epsilon lr((tau^((2+mu)(1-epsilon))
         +tau^(2(1-epsilon)+alpha(1+epsilon)))).
  $ <eq-quadratic-improvement>
  Both exponents exceed two. Their excesses are $mu(2-mu)/4$ and
  $alpha-(2-alpha)mu/4$, respectively, positive since $0<mu<1/2$
  and $alpha>3/4$. Choose $tau_0$ so that the right side is at most
  $tau^2$ for all $tau<=tau_0$. The constants were obtained with the
  fixed coefficient one in @eq-quadratic-induction, so this choice is
  independent of $h$ and $m$. Starting at $m=2$ proves the induction
  through $N$. No pointwise divergence identity was used.

  *Conclusion.* We have proved @uc-local-error and the uniform $H^1$
  bound on $e_j$. Add the semidiscrete bound and use the bounded step
  ratios to obtain @uc-nodal-stability. The triangle inequality and
  @lem-spatial give @uc-total-error. Finally, $Y_n,Q_n$ are uniformly
  bounded in $H^1$ and $abs(Sigma_n)<=C$ by @prop-energy. In either type
  of step, the equations and @eq-B111 give
  $
    norm(overline(partial)_tau bold(v)_h^n)_(-1,h)
    & <=nu norm(Q_n)_1+C norm(Y_n)_1^2<=C, \
    abs(overline(partial)_tau S_h^n)
    & <=abs(Sigma_n)/T+C norm(Y_n)_1^2 norm(Q_n)_1<=C.
  $
  This proves @uc-time-stability and, by summing the squares with weights
  $tau_n$, the corresponding time-integrated bounds.
]

== Error bounds in terms of the numerical history <sec-history-error>

For a fixed run we can also estimate the error in terms of the numerical
history, without the small time-step threshold of @thm-original.
Use $M$ from @eq-X-d and define
$
  Lambda_h=sum_(n=3)^N tau_n norm(Y_n)_1^2, quad
  Gamma_h=sum_(n=3)^N tau_n M(Y_n)^2.
$ <hist-history>
The first quantity is uniformly bounded by @uc-nodal-stability for
sufficiently small steps. The second monitors stronger spatial norms.

#statement([Theorem], title: [Error estimate controlled by the numerical history])[
  Assume the spatial hypotheses of @sec-space, $bold(v)^0 in dot(bold(X))$, the initialization
  in @sec-scheme, and the mesh assumptions @eq-alpha–@eq-grading with the
  stated ratio bounds. For $0<tau<=min(1,T)$ take either of the following histories,
  $
    cal(R)_h=cases(
      Lambda_h & "when " dot(bold(X))_h subset dot(bold(X)),
      Gamma_h & "for any of the stated conforming mixed spaces".
    )
  $ <hist-R>
  With the dissipation of @uc-dissipation, there are constants $C_0,C_1>0$, independent of $h$, $tau$, $N$, and the
  numerical history, such that
  $
    max_(0<=n<=N) cal(E)^n+cal(D)_N
    <=C_0 exp(C_1 cal(R)_h)tau^4.
  $ <hist-error-bound>
  Consequently, for $1<=n<=N$,
  $
    & norm(bold(v)(t_n)-bold(v)_h^n)
      <=C_0 h^2 sigma(t_n)^(-1/2)+C_0 exp(C_1 cal(R)_h)tau^2, \
    & abs(exp(-t_n/T)-S_h^n)
      <=C_0 exp(C_1 cal(R)_h)tau^2.
  $ <hist-total-error>
  The constants may depend on the fixed data, $nu$, $T$, the domain,
  the spatial approximation constants, the grading constants, and the ratio
  bound. No relation between $tau$ and $h$ is imposed. There is also no
  smallness requirement on an individual history coefficient or on $cal(R)_h$.
  In particular, a uniform bound $cal(R)_h<=K$ gives a uniform second-order temporal
  error estimate, with a constant depending on $K$.
] <thm-history-error>

#proof[
  For the $Gamma_h$ choice, use $D_n=B_h (d_n,X_n)+B_h (Y_n,d_n)$.
  The separate pairing estimates from @eq-B-linear give
  $
    norm(D_n)_(-1,h)<=C(M(X_n)+M(Y_n))norm(d_n).
  $
  For the $Lambda_h$ choice, use @eq-D-split. Exact divergence freedom
  and the two-dimensional Ladyzhenskaya inequality give
  $
    norm(B_h (d_n,d_n))_(-1,h)<=norm(d_n)_(L^4)^2
    <=C norm(d_n) norm(d_n)_1<=C norm(d_n)(1+norm(Y_n)_1).
  $
  Thus @eq-X-d gives @eq-D-majorant in both cases with $b_n=0$ and
  $
    a_n=C(sigma(t_(n-2))^(-1/2)+omega_n), quad
    omega_n=cases(
      norm(Y_n)_1^2 & "for " Lambda_h,
      M(Y_n)^2 & "for " Gamma_h.
    )
  $
  By @eq-integrable-coefficient, $sum_(n=3)^N tau_n a_n<=C(1+cal(R)_h)$.
  Apply @eq-prefix-energy at $j=N$ to prove @hist-error-bound. Taking
  square roots and applying @lem-spatial proves @hist-total-error.
]

The energy identity and the history criterion involve different temporal
combinations. Indeed, the definitions give the exact identity
$
  tilde(bold(v))_h^n-overline(bold(v))_h^n
  =tau_n/2 lr((overline(partial)_tau bold(v)_h^(n-1)-overline(partial)_tau bold(v)_h^n)), quad n>=3.
$ <hist-average-extrapolation>
The joint energy controls the midpoint values. The proof in
@sec-nodal-closure obtains the nodal bound by summing the localized
midpoint errors. The next estimate uses the full numerical history,
including startup.

#block(breakable: false)[
  #statement([Proposition], title: [Strong stability under a full numerical-history bound])[
    Use $Y_1=bold(v)_h^0$, $Y_2=bold(v)_h^1$, and $Y_n=tilde(bold(v))_h^n$ for $n>=3$, and define
    $ hat(Gamma)_h=sum_(n=1)^N tau_n M(Y_n)^2. $ <hist-full-Gamma>
    Under the same spatial and temporal assumptions, the solution satisfies
    $
      & max_(0<=n<=N) (norm(bold(v)_h^n)_1^2+abs(S_h^n)^2) \
      & quad +sum_(n=1)^2 tau_n norm(A_h bold(v)_h^n)^2
        +sum_(n=3)^N tau_n norm(A_h overline(bold(v))_h^n)^2 \
      & quad +sum_(n=1)^N tau_n
        (norm(overline(partial)_tau bold(v)_h^n)^2+abs(overline(partial)_tau S_h^n)^2)
        <=C_0 exp(C_1 hat(Gamma)_h).
    $ <hist-strong-bound>
    Here $C_0,C_1$ are independent of $h$, $tau$, $N$, and the numerical history.
    In particular, a uniform bound on $hat(Gamma)_h$ implies the displayed
    strong stability estimates without a $tau$–$h$ condition.
  ] <prop-history-strong>
]

#proof[
  Let $Q_n,Sigma_n$ be the stage values in @tab-error-notation and set
  $G_n=B_h (Y_n,Y_n)$. The Riesz definition of $B_h$, the skew form, and
  the $L^2$ contraction of $bb(P)_h$ give
  $
    norm(G_n)
    <=C norm(Y_n)_(L^infinity)norm(Y_n)_1
    <=C M(Y_n)norm(Y_n)_1.
  $ <hist-strong-load>
  Put $H_n=norm(bold(v)_h^n)_1^2$, $mu_n=M(Y_n)^2$, and let $J_(1,n)$ equal
  $norm(bold(v)_h^n-bold(v)_h^(n-1))_1^2$ for $n=1,2$ and zero for $n>=3$.
  By @prop-energy, both $abs(Sigma_n)$ and $norm(Q_n)$ are uniformly bounded.
  Testing the velocity equation by $2tau_n A_h Q_n$ and applying Young's
  inequality therefore yields
  $
    H_n-H_(n-1)+J_(1,n)+nu tau_n norm(A_h Q_n)^2
    <=C tau_n norm(G_n)^2
    <=C tau_n mu_n norm(Y_n)_1^2.
  $ <hist-H1-recurrence>
  At startup, $norm(Y_n)_1^2=H_(n-1)$. At a Crank–Nicolson step, the bounded
  extrapolation coefficients give
  $ norm(Y_n)_1^2<=C_r (H_(n-1)+H_(n-2)). $ <hist-extrapolated-H1>
  Consequently, for $Z_m=max_(0<=j<=m)H_j$, @hist-H1-recurrence implies
  $ Z_m<=(1+C tau_m mu_m)Z_(m-1), quad 1<=m<=N, $ <hist-Z-recurrence>
  where the constant incorporates the ratio bound. Iteration gives
  $
    max_(0<=n<=N)norm(bold(v)_h^n)_1^2
    <=H_0 exp(C hat(Gamma)_h)
    <=C exp(C hat(Gamma)_h).
  $ <hist-H1-bound>
  The last inequality follows from @eq-Ph-stable and $bold(v)^0 in dot(bold(X))$.
  Again, all coefficients multiply known history values, so no individual
  step-size smallness condition is needed.

  Using @hist-strong-load and @hist-H1-bound, we obtain
  $
    sum_(n=1)^N tau_n norm(G_n)^2
    <=C hat(Gamma)_h exp(C hat(Gamma)_h).
  $ <hist-full-load-sum>
  Summing @hist-H1-recurrence before its final inequality, and dropping
  the nonnegative terminal and jump terms, gives
  $
    sum_(n=1)^N tau_n norm(A_h Q_n)^2
    <=C lr((H_0+sum_(n=1)^N tau_n norm(G_n)^2))
    <=C(1+hat(Gamma)_h)exp(C hat(Gamma)_h)
    <=C exp(C hat(Gamma)_h).
  $ <hist-Stokes-sum>
  The last constant in the exponential has been enlarged.

  Finally, the two scheme equations imply
  $
    norm(overline(partial)_tau bold(v)_h^n)^2
    <=C(norm(A_h Q_n)^2+norm(G_n)^2),
  $ <hist-velocity-time>
  $
    abs(overline(partial)_tau S_h^n)^2
    <=C(abs(Sigma_n)^2+norm(G_n)^2 norm(Q_n)^2)
    <=C(1+norm(G_n)^2).
  $ <hist-time-differences>
  Multiply by $tau_n$ and sum. Using @hist-full-load-sum and
  @hist-Stokes-sum together with $sum_n tau_n=T$ proves the time-difference
  part of @hist-strong-bound. The scalar nodal bound follows from
  @prop-energy. Since $Q_n=bold(v)_h^n$ at startup and $Q_n=overline(bold(v))_h^n$ afterwards,
  the Stokes sum has exactly the form displayed in the proposition.
]

A uniform bound on $Gamma_h$ alone gives the estimates from step
three onwards, using the startup $H^1$ bounds. For the full Stokes
sum the explicit loads at the two startup steps must also be controlled.

= Strong stability of the numerical solution <sec-strong>

#proof[
  We prove @thm-main. The scalar and velocity bounds follow from
  @prop-energy and @thm-original. In particular,
  $ max_(0<=n<=N)norm(bold(v)_h^n)_1<=C. $ <eq-strong-H1>
  Apply the maximum-norm inverse estimate to the temporal error only.
  By @lem-smoothing, @eq-discrete-GN, @uc-local-error and @eq-coupling,
  for $n>=1$,
  $
    norm(bold(v)_h^n)_(L^infinity)
    & <=norm(bold(v)_h (t_n))_(L^infinity)+C h^(-1)norm(e_n) \
    & <=C sigma(t_n)^(-1/4)+C tau^2/h<=C_K sigma(t_n)^(-1/4).
  $ <eq-strong-Linfty>
  This proves @eq-main-nodes. For $n>=3$, $Y_n$ extrapolates two
  positive-time nodes. The bounded coefficients, @hist-strong-load
  and @eq-strong-Linfty therefore give directly
  $
    norm(G_n)^2<=C norm(Y_n)_(L^infinity)^2 norm(Y_n)_1^2
    <=C_K sigma(t_(n-2))^(-1/2).
  $ <eq-load-CN>

  At startup, @eq-strong-H1, @eq-discrete-GN and @eq-inverse give
  $
    norm(G_n)^2<=C norm(Y_n)norm(Y_n)_1^2 norm(A_h Y_n)<=C h^(-1), quad n=1,2.
  $
  These steps contribute at most $C delta/h<=C tau^4/h<=C K tau^2$.
  Hence @eq-integrable-coefficient gives
  $ sum_(n=1)^N tau_n norm(G_n)^2<=C_K. $ <eq-load-sum>
  Sum the first inequality of @hist-H1-recurrence, then apply
  @hist-velocity-time and @hist-time-differences with weights $tau_n$.
  This proves @eq-main-strong, with $Q_n=bold(v)_h^n$ at startup and
  $Q_n=overline(bold(v))_h^n$ afterwards.
]

= Numerical experiments <sec-numerics>

This section specifies reproducible experiments for the unforced problem on
$Omega=(0,1)^2$, with $nu=T=1$. The numerical entries and plot panels are
intentionally empty: the configurations below are proposed tests, and no measured
convergence rates or stability outcomes are asserted.

== Spatial discretization and a nonsmooth initial velocity

The principal study uses the exactly divergence-free Scott–Vogelius
$P_2$–$P_1^"disc"$ pair. Divide the square into $m times m$ cells of width
$ell=1/m$ and split each cell along its southwest–northeast diagonal.
Apply the three-way Alfeld split by joining the barycenter of each original
triangle to its three vertices. For comparison, use the continuous
Taylor–Hood $P_2$–$P_1$ pair on the original triangulation. Both discretizations
have zero velocity boundary values and a mean-zero pressure. The Alfeld split is the barycentric refinement relevant to
@GuzmanNeilan2018, rather than a six-triangle subdivision.
In both cases, record $h=max_(K in cal(T)_h) "diam"(K)$, not $ell$.
For these prescribed affine meshes, $h=sqrt(2)/m$; the Alfeld split retains the
longest original edges. Use the skew form throughout and initialize with the
$L^2$ projection $bold(v)_h^0=bb(P)_h bold(v)^0$, $S_h^0=1$.

Take $beta=7/4$ and define
$
  f(x)=[x(1-x)]^beta, quad psi(x, y)=f(x)f(y), quad
  bold(v)^0 (x,y)=mat(f(x)f'(y); -f'(x)f(y)),
$ <eq-numerical-initial>
where $f'(x)=beta[x(1-x)]^(beta-1) (1-2x)$.
This datum belongs to $dot(bold(X)) ∩ L^infinity (Omega)^2$ but not to $H^2 (Omega)^2$.
Indeed, $f$ and $f'$ are bounded, continuous, and zero at both endpoints.
Near zero, $f''(x)$ has a nonzero leading term proportional to $x^(-1/4)$,
which is square-integrable; the endpoint at one is identical. Thus $f in H^2 (0,1)$
and $bold(v)^0 in H_0^1 (Omega)^2$. The two mixed derivatives of $psi$ cancel in
$nabla dot bold(v)^0$. On the other hand, $f'''(x)$ has a nonzero leading term
proportional to $x^(-5/4)$. Hence
$partial_(x x) v_2^0=-f'''(x)f(y)$ is not square-integrable on a strip with
$1/4<y<3/4$, proving the asserted failure of $H^2$ regularity.

Use the explicit temporal grid specified in @sec-scheme with exponent
$kappa=1/(1-alpha)$. The default is $kappa=5$ ($alpha=4/5$).
Record the actual largest step $tau=max_n tau_n$ for every run.
The planned integers $N$ below count all time steps, including the two Euler–SAV
startup steps. Keep the final-time parameter $T$ in $S_h (t)=exp(-t/T)$ fixed
when constructing references or stopping a run at an intermediate observation time.

== Error definitions and reference validation

For a fixed finite element space, compute a time reference $bold(v)_"ref"$ using the
same spatial matrices, convection form, quadrature, and initial projection.
Subdivide every trial interval into $q$ equal subintervals, beginning with
$q=8$, and successively double $q$. Apply the same two-step startup to each
reference grid. All trial nodes are then reference nodes, so no temporal
interpolation is needed. Define
$
  E_v^T=norm(bold(v)_h^N-bold(v)_"ref" (T)), quad
  E_v^"max"=max_(0<=n<=N) norm(bold(v)_h^n-bold(v)_"ref" (t_n)),
$ <eq-numerical-time-errors>
$
  E_S^"max"=max_(0<=n<=N) abs(e_S^n)
  =max_(0<=n<=N) abs(S_h^n-exp(-t_n/T)).
$ <eq-numerical-scalar-error>
The scalar error uses the exact reference. For successive resolutions, calculate
the observed order from the actual largest steps,
$
  q_E=ln(E_"coarse"/E_"fine") /
  ln(tau_"coarse"/tau_"fine").
$ <eq-numerical-rate>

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

*Temporal study.* Keep the Scott–Vogelius space fixed at $m=32$, use $kappa=5$, and
take $N=32,64,128,256$. Repeat on $m=64$ and with the Taylor–Hood comparison space. Comparing each run with its reference in the identical spatial space
isolates temporal error from spatial approximation error. Report both the
final-time error and the maximum over all trial nodes.
As an optional amplitude check, repeat selected temporal and energy runs with
$32 bold(v)^0$, recomputing its initial projection and all reference solutions.

#result-table(
  (0.7fr, 0.9fr, 1fr, 1.1fr, 0.75fr, 1.1fr, 0.75fr),
  ([$N$], [$tau$], [$E_v^T$], [$E_v^"max"$], [$q_v$], [$E_S^"max"$], [$q_S$]),
  (
    ([32], blank, blank, blank, blank, blank, blank),
    ([64], blank, blank, blank, blank, blank, blank),
    ([128], blank, blank, blank, blank, blank, blank),
    ([256], blank, blank, blank, blank, blank, blank),
  ),
  [Planned temporal convergence study for Scott–Vogelius, $m=32$, $kappa=5$.
    Orders $q_v,q_S$ refer to the two maximum errors. All measured entries are blank.],
  [],
) <tab-numerical-time>

*Spatial study.* Use $m=8,16,32,64$ and observe at fixed positive times
$t_*=1/4$ and $t_*=1$. For each observation time, generate a separate grid
with $delta=frac(t_*, D_N)$ in @eq-explicit-grid. This places the last node at
$t_*$ while keeping $T=1$ in the SAV equations and $S_h (t)=exp(-t)$.
For each mesh, refine time until its temporal uncertainty
is negligible relative to the smallest reported spatial error. Start the spatial
reference at $m_"ref"=128$ and refine it further under the same $5%$ validation
criterion. Integrate differences between finite element functions on a common
refinement of their triangulations. Do not replace the fine function by its nodal
interpolant on the coarse mesh. The reference is a resolved numerical solution,
not an exact solution. At the node satisfying $t_n=t_*$, use
$E_x (t_*)=norm(bold(v)_h^n-bold(v)_"ref" (t_*))$ and compute spatial orders
using the actual diameter ratios $h_"coarse"/h_"fine"$.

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

*Grading study.* On the fixed Scott–Vogelius mesh $m=32$, repeat
$N=32,64,128,256$ for $kappa=1,3,5,6$ using independently validated same-space
references. The first choice is a uniform grid. The choices $kappa=1,3$ lie
outside the sufficient grading range $kappa>4$ proved here, and serve as
comparisons. Fit orders against measured $tau$, and inspect maximum-node errors
as well as final-time errors so that the initial layer is not omitted.

#result-table(
  (0.7fr, 0.8fr, 0.95fr, 1.2fr, 1fr, 1.2fr),
  ([$kappa$], [$N$], [$tau$], [$E_v^"max"$], [Fitted $q_v$], [$E_S^"max"$]),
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
  [],
  height: 29mm,
) <fig-numerical-grading>

== Energy identities and independent space–time refinement

For both finite element families, test the joint energy
$E^n=norm(bold(v)_h^n)^2+abs(S_h^n)^2$ on $m=16$, with $kappa=1,5$ and
$N=4,8,16,32$. Define the nonnegative step dissipation by
$
  D_n=cases(
    norm(bold(v)_h^n-bold(v)_h^(n-1))^2+abs(S_h^n-S_h^(n-1))^2
    +2tau_n norm(bold(v)_h^n)_1^2+2tau_n abs(S_h^n)^2 & quad 1<=n<=2,
    2tau_n norm(overline(bold(v))_h^n)_1^2+2tau_n abs(overline(S)_h^n)^2 & quad n>=3.
  )
$ <eq-numerical-dissipation>
The identities predict $R_n=E^n-E^(n-1)+D_n=0$ in exact arithmetic for every
positive step size. Record
$
  eta_E=max_n abs(R_n)/E^0, quad
  eta_C=abs(E^N+sum_(n=1)^N D_n-E^0)/E^0, quad
  G_+=max_n max(0, E^n-E^(n-1))/E^0.
$ <eq-numerical-energy-check>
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

For the independent-refinement study, use $kappa=5$, $m=16,32,64$, and
$N=4,8,16,32,64$ for each pair. For either pair, @thm-original requires sufficiently
small $tau$ independent of $h$. Also report
$ R_"ex"=tau^2/h, quad R_"wk"=tau^2/h^(1+epsilon), quad epsilon=1/2. $
A bounded $R_"ex"$ suffices for @thm-main for both pairs. The second ratio
records the more restrictive scaling from applying an inverse inequality to
both errors in @eq-B-product. It is included for comparison only.
Compare same-space errors and energy
diagnostics throughout the sweep.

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
  [Blank independent-refinement diagnostics for the planned $N=8$, $kappa=5$ slice of the sweep.
    All ratios use the actual largest time step and maximum triangle diameter.],
  [],
) <tab-numerical-coupling>

#empty-panel(
  [Reserved panel for $E^n/E^0$ and $(E^n+sum_(j=1)^n D_j)/E^0$ versus $t_n$
    in selected coarse-step runs. No computed energy traces are shown.],
  [],
  height: 29mm,
) <fig-numerical-energy>

== Strong-stability diagnostics

For each finite element family, use $kappa=5$, $m=16,32,64$, and $N=4m$.
This gives $tau asymp h$, so that $R_"ex"=O(h)$ and
$R_"wk"=O(h^(1/2))$ for $epsilon=1/2$. Record the four quantities
$
  M_1=max_(0<=n<=N) norm(bold(v)_h^n)_1^2, quad
  M_infinity=max_(1<=n<=N) sigma(t_n)^(1/2)norm(bold(v)_h^n)_(L^infinity)^2,
$
$
  J_t=sum_(n=1)^N tau_n norm(overline(partial)_tau bold(v)_h^n)^2, quad
  J_A=sum_(n=1)^2 tau_n norm(A_h bold(v)_h^n)^2
  +sum_(n=3)^N tau_n norm(A_h overline(bold(v))_h^n)^2.
$
For both pairs, @thm-original predicts a uniform $M_1$ independently
of the mesh ratio. The other three diagnostics are covered by the additional
strong estimates once their sufficient conditions hold. Keep the nodal
startup terms and midpoint Crank–Nicolson terms in $J_A$ as written.

Evaluate the velocity maximum norm by elementwise polynomial optimization,
including edge and interior extrema of the Euclidean norm. If an approximate
maximum is obtained by sampling, refine the sampling independently until this
diagnostic is resolved; a vertex maximum alone does not define the finite element
$L^infinity$ norm. Compute $A_h v_h$ through the mass-matrix Riesz problem on
$dot(bold(X))_h$, namely $(A_h v_h,z_h)=(nabla v_h,nabla z_h)$ for every $z_h in dot(bold(X))_h$,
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

== Numerical-history diagnostics

For the same runs, record $Lambda_h$ from @hist-history and
$hat(Gamma)_h$ from @hist-full-Gamma. The first quantity is uniformly bounded for
both families by @thm-original.
The second applies to either family and includes the two startup loads.
Use $Y_1=bold(v)_h^0$, $Y_2=bold(v)_h^1$, and $Y_n=tilde(bold(v))_h^n$ for $n>=3$ when computing
the latter quantity. The velocity maximum norm is evaluated as described
above, and $norm(nabla Y_n)_(L^4)$ is evaluated by integrating
$abs(nabla Y_n)^4$ elementwise. For piecewise quadratic velocities this
integrand is polynomial of degree four.

#result-table(
  (0.8fr, 0.7fr, 0.8fr, 1.4fr, 1.4fr),
  ([Pair], [$m$], [$N$], [$Lambda_h$], [$hat(Gamma)_h$]),
  (
    ([TH], [16], [64], blank, blank),
    ([TH], [32], [128], blank, blank),
    ([TH], [64], [256], blank, blank),
    ([SV], [16], [64], blank, blank),
    ([SV], [32], [128], blank, blank),
    ([SV], [64], [256], blank, blank),
  ),
  [Blank numerical-history diagnostics for the strong-stability runs.
    Uniformly bounded histories give the sufficient criteria in
    @thm-history-error and @prop-history-strong.],
  [],
) <tab-numerical-history>

Also record these quantities in the independent-refinement sweep.
For both families, the first history sum tests a bound already proved
without a coupling condition. The second history sum is a separate
strong-regularity diagnostic.

= Conclusions <sec-conclusions>

The two backward Euler steps and the graded Crank–Nicolson steps give a
unique solution and a joint energy identity for every positive step.
For solenoidal $H_0^1$ initial data, $3/4<alpha<1$ and sufficiently small
$tau$ independent of $h$, the nodal velocity is uniformly bounded in $H^1$.
Both exactly and weakly divergence-free spaces give the total velocity bound
$C(tau^2 sigma(t_n)^(2alpha-3/2)+h^2 sigma(t_n)^(-1/2))$.

Averaging the equation reduces consistency to second derivatives.
The localized joint energy estimate controls the sum of midpoint errors
after any positive time $s>=t_2$ by $C tau s^(alpha-1)$ in $H^1$.
The choices $s=t_2$ and $s=2tau$ separate the two parts of the nodal error
in @eq-node-split. This permits the same quadratic estimate in the skew
form for both finite element families. A bounded ratio $tau^2/h$ suffices
for the additional strong estimates of @thm-main.

*Formal verification.* In the accompanying Lean project,
`CNSAV.main_on_graded_mixed_mesh` treats general two-sided meshes and
`CNSAV.main_on_explicit_mixed_mesh` specializes the result to @eq-explicit-grid.
Lean counts the Crank–Nicolson steps separately, so its grid index is
$N-2$ for the $N$ steps used here. The scalar damping parameter is $gamma=1/T$.
The proof constructs the Galerkin trajectory and uses the averaged residuals.
For weakly divergence-free velocities it obtains @eq-midpoint-tail by
weighted Cauchy–Schwarz and summation by parts. For exactly divergence-free
velocities it can instead use the diagonal bound in @sec-history-error
and the contractivity of the Crank–Nicolson resolvent.
The spatial comparison assumes the projected error equation, bounds on the
continuous load and its derivative, spatial approximation estimates and
Stokes semigroup estimates, including the bound on the propagated convection
difference. The finite element spaces and their local inequalities are
represented abstractly.

#set heading(numbering: "A.1")
#counter(heading).update((0,))
= Weighted semidiscrete smoothing <sec-appendix>

We prove @lem-smoothing, including the weakly divergence-free case.
For the time-derivative estimates in this appendix, set
$y=partial_t bold(v)_h$ and $eta=partial_(t t) bold(v)_h$.
For each fixed $h$, @eq-semidiscrete is a smooth finite-dimensional ODE.
Its $L^2$ energy identity prevents finite-time blowup, so its solution and
time derivatives exist on $[0,T]$.
All positive-power time-weighted initial boundary terms used below are zero
for this fixed $h$. No uniform bound on the unweighted initial derivatives
is presumed. We show explicitly that the resulting estimates have constants
independent of $h$.

== Basic energy and the first unweighted integral

Testing the semidiscrete equation by $bold(v)_h$ gives
$ 1/2 dif/(dif t) norm(bold(v)_h)^2+nu norm(bold(v)_h)_1^2=0. $ <eq-app-energy>
The strong convection estimate @eq-B-L2 with equal arguments yields
$
  norm(B_h (bold(v)_h,bold(v)_h))<=C norm(bold(v)_h)^(1/2)norm(bold(v)_h)_1 norm(A_h bold(v)_h)^(1/2).
$ <eq-app-convection>
Testing by $A_h bold(v)_h$ and applying Young's inequality gives, for
$g(t)=norm(bold(v)_h (t))_1^2$,
$ g'(t)+nu norm(A_h bold(v)_h)^2<=C_nu norm(bold(v)_h)^2 g(t)^2. $ <eq-app-H1-diff>
This is an inequality of the form $g'<=f(t)g$ with
$f(t)=C_nu norm(bold(v)_h (t))^2 g(t)$.
The integral of $f$ is bounded by @eq-app-energy.
Since $g(0)<=C norm(bold(v)^0)_1^2$ by @eq-Ph-stable, Gronwall's inequality first
controls $sup g$. Integrating @eq-app-H1-diff then controls the Stokes term:
$ sup_(0<=t<=T) norm(bold(v)_h (t))_1^2+integral_0^T norm(A_h bold(v)_h (t))^2 dif t<=C. $ <eq-app-base>
No smallness assumption on the data is used.
The equation, @eq-app-convection, and Cauchy–Schwarz in time now imply
$
  integral_0^T norm(y(t))^2 dif t
  <=C integral_0^T lr((norm(A_h bold(v)_h (t))^2+norm(B_h (bold(v)_h (t),bold(v)_h (t)))^2)) dif t<=C.
$ <eq-app-y-integral>

== The first time derivative

Differentiate once:
$ y'+nu A_h y+B_h (bold(v)_h,y)+B_h (y,bold(v)_h)=0. $ <eq-app-y-equation>
For any $v in dot(bold(X))_h$, the skew form and two-dimensional interpolation give
$
  abs(b(v,bold(v)_h,v))
  <=C norm(bold(v)_h)_1 norm(v)norm(v)_1
  +C norm(bold(v)_h)_(L^4)norm(v)^(1/2)norm(v)_1^(3/2)
  <=nu/2 norm(v)_1^2+C norm(v)^2.
$ <eq-app-linear-energy>
The constant is bounded by @eq-app-base.
This estimate retains the divergence correction in the weakly divergence-free
case. Since $b(bold(v)_h,y,y)=0$, testing @eq-app-y-equation by $y$ gives
$ dif/(dif t)norm(y)^2+nu norm(y)_1^2<=C norm(y)^2. $
Multiply by $t$ and integrate from zero to $t$. The derivative of the weight
produces $integral_0^t norm(y(s))^2 dif s$, which is controlled by
@eq-app-y-integral. Therefore
$ t norm(y(t))^2+integral_0^t s norm(y(s))_1^2 dif s<=C. $ <eq-app-y-L2>

We also need a strong estimate for the linearized operator. For $v in dot(bold(X))_h$,
@eq-B-L2, Poincaré's inequality, and @eq-app-base give
$
  norm(B_h (bold(v)_h,v)+B_h (v,bold(v)_h))
  <=C norm(v)_1^(1/2)norm(A_h v)^(1/2).
$ <eq-app-linear-strong>
In particular, the divergence correction involving $(nabla dot v)bold(v)_h$ is
estimated by $norm(nabla v)_(L^4)norm(bold(v)_h)_(L^4)$; a uniform maximum norm of
$bold(v)_h$ is not used.
Test @eq-app-y-equation by $A_h y$ and apply Young's inequality:
$ dif/(dif t)norm(y)_1^2+nu norm(A_h y)^2<=C norm(y)_1^2. $
After multiplication by $t^2$, the weight derivative is
$2t norm(y)_1^2$. Thus @eq-app-y-L2 yields
$ t^2 norm(y(t))_1^2+integral_0^t s^2 norm(A_h y(s))^2 dif s<=C. $ <eq-app-y-H1>
Finally, @eq-app-y-equation and @eq-app-linear-strong imply
$ norm(eta)^2<=C(norm(A_h y)^2+norm(y)_1^2). $
Consequently
$ integral_0^T s^2 norm(eta(s))^2 dif s<=C. $ <eq-app-eta-integral>
This estimate supplies the derivative-of-weight term in the next step.

== The second time derivative in the $L^2$ norm

Differentiate @eq-app-y-equation:
$ eta'+nu A_h eta+B_h (bold(v)_h,eta)+B_h (eta,bold(v)_h)=-2B_h (y,y). $ <eq-app-eta-equation>
For a general weakly divergence-free space, Hölder's inequality applied to
the skew form gives
$
  norm(B_h (y,y))_(-1,h)
  <=C(norm(y)_(L^4)norm(y)_1+norm(y)_(L^4)^2).
$
Hence
$
  norm(B_h (y,y))_(-1,h)^2
  <=C(norm(y)norm(y)_1^3+norm(y)^2 norm(y)_1^2).
$ <eq-app-forcing-dual>
The pointwise consequences of @eq-app-y-L2 and @eq-app-y-H1 are
$norm(y(t))<=C t^(-1/2)$ and $norm(y(t))_1<=C t^(-1)$.
They show that
$ t^3 norm(B_h (y(t),y(t)))_(-1,h)^2<=C(t^(-1/2)+1), $ <eq-app-forcing-weight>
which is integrable at zero.

Testing @eq-app-eta-equation by $eta$, repeat @eq-app-linear-energy with
$nu/4$ in place of $nu/2$, and allocate another $nu/4$ to the forcing term.
This yields
$
  dif/(dif t)norm(eta)^2+nu norm(eta)_1^2
  <=C norm(eta)^2+C norm(B_h (y,y))_(-1,h)^2.
$
Multiply by $t^3$ and integrate. The term from differentiating $t^3$ is
$3integral_0^t s^2 norm(eta(s))^2 dif s$ and is bounded by
@eq-app-eta-integral. Also
$integral_0^t s^3 norm(eta(s))^2 dif s
<=T integral_0^t s^2 norm(eta(s))^2 dif s<=C$.
The weighted forcing is bounded by @eq-app-forcing-weight. Thus
$ t^3 norm(eta(t))^2+integral_0^t s^3 norm(eta(s))_1^2 dif s<=C. $ <eq-app-eta-L2>

== The second time derivative in the $H^1$ norm

From @eq-app-y-equation and @eq-app-linear-strong,
$ nu norm(A_h y)<=norm(eta)+C norm(y)_1^(1/2)norm(A_h y)^(1/2). $
Absorbing the last term gives
$ norm(A_h y(t))<=C(norm(eta(t))+norm(y(t))_1)<=C_T t^(-3/2), $ <eq-app-Ay>
where @eq-app-eta-L2 and @eq-app-y-H1 were used.
The strong convection estimate now implies
$
  norm(B_h (y(t),y(t)))
  <=C norm(y(t))^(1/2)norm(y(t))_1 norm(A_h y(t))^(1/2)
  <=C_T t^(-2).
$ <eq-app-forcing-strong>
Test @eq-app-eta-equation by $A_h eta$. The linearized terms are controlled
by @eq-app-linear-strong, and the forcing by @eq-app-forcing-strong.
After Young's inequality,
$
  dif/(dif t)norm(eta)_1^2+nu norm(A_h eta)^2
  <=C norm(eta)_1^2+C_T t^(-4).
$
Multiply by $t^4$ and integrate.
The weight derivative is controlled by @eq-app-eta-L2, as is the remaining
linear term because $s^4<=T s^3$ on $[0,T]$.
The forcing becomes a bounded constant after multiplication by $t^4$. We obtain
$ t^4 norm(eta(t))_1^2+integral_0^t s^4 norm(A_h eta(s))^2 dif s<=C. $ <eq-app-eta-H1>
This proves $norm(partial_(t t) bold(v)_h (t))_1<=C_T t^(-2)$.

To finish the remaining Stokes estimate, the original equation and
@eq-app-convection give
$ nu norm(A_h bold(v)_h)<=norm(y)+C norm(A_h bold(v)_h)^(1/2). $
Absorption and @eq-app-y-L2 yield
$ norm(A_h bold(v)_h (t))+norm(partial_t bold(v)_h (t))<=C_T t^(-1/2). $
Together with @eq-app-base, @eq-app-y-H1, and @eq-app-eta-H1, these are the
claims of @lem-smoothing. Replacing $t$ by $sigma(t)=min(1, t)$ only changes
constants on the fixed interval $[0,T]$.
All constants depend on uniform spatial inequalities and the initial $H^1$
norm, not on the possibly large fixed-$h$ values of $partial_t bold(v)_h (0)$ or $partial_(t t) bold(v)_h (0)$.
#h(1fr) $square$

#pagebreak(weak: true)
#bibliography(bytes(bib-data.text), style: "springer-mathphys")

