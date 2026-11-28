// Formal English corrigendum; native, self-contained Typst source.
// Compile: typst compile chapter5_smooth_corrigendum.typ chapter5_smooth_corrigendum.pdf
// No external Typst packages, bibliography files, or LaTeX installation required.
// Keep spaces after scripts before domain/function parentheses.
// Use 'slash' for quotient spaces, and 'dot (...)' for divergence.
// Optional authorship metadata: fill only with the actual corrigendum authors.
#let authors = ()
#let title = [Corrigendum to Chapter 5]
#let subtitle = [Corrections to the smooth-data Crank–Nicolson–SAV–FEM formulas]
#set document(
  title: "Corrigendum to Chapter 5: Corrections to the smooth-data Crank–Nicolson–SAV–FEM formulas",
  author: authors,
)
#set page(
  paper: "a4",
  margin: (top: 23mm, bottom: 23mm, left: 24mm, right: 24mm),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 {
      set text(size: 8.5pt, fill: rgb("#555555"))
      [Corrigendum: smooth-data CN–SAV formula corrections]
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
#show math.equation: set block(above: 0.7em, below: 0.7em)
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
#let proof(body) = block(breakable: true, above: 0.4em, below: 0.65em)[
  *Proof.* #body #h(1fr) $square$
]
#let unnum(body) = {
  set math.equation(numbering: none)
  body
}
#let bib-data = ```yaml
Original:
  type: Thesis
  title: "Numerical methods for the 2D incompressible Navier–Stokes–Fokker–Planck equation"
  author: ["唐现功"]
  note: "Thesis manuscript, Chapters 2 and 5, source file thesis.tex. The title-page metadata records a defence date of 25 May 2023."
```

#align(center)[
  #text(size: 19pt, weight: "bold")[#title]
  #v(0.35em)
  #text(size: 14pt)[#subtitle]
  #if authors.len() > 0 {
    v(0.7em)
    authors.join(", ")
  }
]
#v(0.65em)
#block[
  #set text(size: 10pt)
  *Abstract.* This note records corrections to the notation, energy identities, consistency decomposition and local error estimates in Chapter 5 of the thesis _Numerical methods for the 2D incompressible Navier–Stokes–Fokker–Planck equation_. The original chapter's notation is retained throughout. The corrections restore gradients and squares in the energy dissipation, the signs of two consistency terms, the endpoint-average factor in the auxiliary variable, and the test-function norm in the nonlinear error estimate. Integral remainder formulas replace the vector-valued Taylor expressions. The smooth-data assumptions and graded time mesh remain those of the original chapter.
]
#v(0.25em)
#text(
  size: 9.5pt,
)[*Keywords:* corrigendum; Navier–Stokes equations; scalar auxiliary variable; Crank–Nicolson method; finite elements; smooth initial data.]

= Source and original notation <sec-source>

This corrigendum concerns Chapter 5, “The Crank–Nicolson–SAV–FEM scheme for the Navier–Stokes equations with smooth initial data,” of the manuscript @Original. Its source file is #raw("thesis.tex"), and its title-page metadata records a defence date of 25 May 2023. Source labels identify locations in that file; equation numbers refer to this note. The setting is the original smooth-data assumption
$ bold(v)^0 in bold(H)^2 ∩ dot(bold(X)) ∩ bold(L)^infinity. $ <eq-data>

The spatially semidiscrete and fully discrete velocities remain $bold(v)_h (t_n)$ and $bold(v)_h^n$, with auxiliary variables $S_h (t_n)$ and $S_h^n$. In particular,
$ S_h (t)=exp(-t/T), quad bold(v)_h^0=bb(P)_h bold(v)^0, quad S_h^0=1. $ <eq-initial>
The chapter's time notation is
$
  tau_n=t_n-t_(n-1), quad r_n=tau_n/tau_(n-1), quad
  overline(t)_n=(t_n+t_(n-1))/2,
$ <eq-mesh-notation>
and
$
  overline(partial)_tau bold(v)_h (t_n) & =frac(bold(v)_h (t_n)-bold(v)_h (t_(n-1)), tau_n), \
              overline(bold(v))_h (t_n) & =frac(bold(v)_h (t_n)+bold(v)_h (t_(n-1)), 2), \
                 tilde(bold(v))_h (t_n) & =lr((1+r_n/2))bold(v)_h (t_(n-1))
                                          -r_n/2 bold(v)_h (t_(n-2)).
$ <eq-time-notation>
The same averages and extrapolation are used for the discrete velocities; the scalar averages retain the notation $overline(S)_h (t_n)$ and $overline(S)_h^n$.

Immediately before #raw("eq:ns-scheme-a1"), the unknown pair must be declared as
$ (bold(v)_h^n,S_h^n) in dot(bold(X))_h times RR. $ <eq-unknown-space>
The weak formulas below use the original trilinear form $b$ from Chapter 2, as do #raw("eq:ns-scheme1") and #raw("eq:ns-scheme2"). This retains its divergence correction for weakly divergence-free finite elements. Under exact divergence freedom, the corresponding projected convective expressions in the original abstract formulation are equivalent.

Chapter 2's velocity estimates apply to the autonomous velocity subsystem under their stated hypotheses. Setting the Fokker–Planck initial datum to zero leaves that component identically zero and recovers the same Navier–Stokes velocity problem. Thus the velocity conclusions of #raw("thm:regularity") and #raw("thm:fem-error") apply in the setting of Chapter 5.

#pagebreak(weak: true)
= Energy identities <sec-energy>

The velocity dissipation in the energy theorem in §5.1 and in #raw("eq:ns-s1") and #raw("eq:ns-s2") requires gradient norms. With the original energy notation,
$ E^n=lr(‖bold(v)_h^n‖)^2+abs(S_h^n)^2. $ <eq-energy-definition>
Testing the startup equations with $2tau_n bold(v)_h^n$ and $2tau_n S_h^n$, respectively, and adding gives, for $n=1,2$,
$
  E^n-E^(n-1) & +lr(‖bold(v)_h^n-bold(v)_h^(n-1)‖)^2
                +abs(S_h^n-S_h^(n-1))^2 \
              & +2tau_n lr(‖nabla bold(v)_h^n‖)^2
                +frac(2tau_n, T)abs(S_h^n)^2=0.
$ <eq-energy-be>
For $n>=3$, the corresponding midpoint tests give
$
  E^n-E^(n-1)
  +2tau_n lr(‖nabla overline(bold(v))_h^n‖)^2
  +frac(2tau_n, T)abs(overline(S)_h^n)^2=0.
$ <eq-energy-cn>
The velocity and scalar convection terms cancel exactly. Consequently,
$ E^n<=E^(n-1)<=lr(‖bold(v)_h^0‖)^2+1. $ <eq-energy-bound>
The initial velocity norm in the original theorem must be squared. The scalar dissipation in the CN scalar identity is $2tau_n abs(overline(S)_h^n)^2/T$, and the sentence introducing it should cite #raw("eq:ns-scheme2"). These identities retain the stated unconditional joint energy stability.

= Consistency decomposition <sec-consistency>

For $n>=3$, retain the definitions of $cal(E)_1^n$, $cal(E)_3^n$, $cal(E)_5^n$ and $cal(E)_6^n$:
$
  cal(E)_1^n & =overline(partial)_tau bold(v)_h (t_n)-partial_t bold(v)_h (overline(t)_n), \
  cal(E)_3^n & =overline(partial)_tau S_h (t_n)-partial_t S_h (overline(t)_n), \
  cal(E)_5^n & =A_h bold(v)_h (overline(t)_n)-A_h overline(bold(v))_h (t_n), \
  cal(E)_6^n & =frac(S_h (overline(t)_n)-overline(S)_h (t_n), T).
$ <eq-original-residuals>
In the original mixed weak form, the convection difference is expressed by
$
  lr((cal(E)_2^n,bold(w)_h)) & =b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),bold(w)_h) \
                             & quad-b(bold(v)_h (overline(t)_n),bold(v)_h (overline(t)_n),bold(w)_h),
$ <eq-convection-residual>
for every $bold(w)_h in dot(bold(X))_h$. This is the weak meaning inherited from the original form $b$; in the exactly divergence-free case it is the original projected expression. Also,
$
  cal(E)_4^n
  =-frac(b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),overline(bold(v))_h (t_n)), exp(-overline(t)_n/T)),
$ <eq-scalar-residual>
since $b(bold(v)_h (overline(t)_n),bold(v)_h (overline(t)_n),bold(v)_h (overline(t)_n))=0$.

The endpoint average of the exact scalar satisfies
$
  frac(overline(S)_h (t_n), exp(-overline(t)_n/T))
  =cosh(tau_n/(2T)).
$ <eq-exponential-average>
Therefore the CN velocity consistency equation in §5.2 is replaced by
$
  & lr((overline(partial)_tau bold(v)_h (t_n),bold(w)_h))
    +lr((nabla overline(bold(v))_h (t_n),nabla bold(w)_h)) \
  & quad+frac(overline(S)_h (t_n), exp(-overline(t)_n/T))
    b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),bold(w)_h) \
  & =lr((cal(E)_1^n+cal(E)_2^n-cal(E)_5^n,bold(w)_h)) \
  & quad+lr([cosh(tau_n/(2T))-1])
    b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),bold(w)_h).
$ <eq-correct-velocity-consistency>
The scalar consistency equation becomes
$
  overline(partial)_tau S_h (t_n)
  &=-frac(1, T)overline(S)_h (t_n) \
  &quad+frac(b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),overline(bold(v))_h (t_n)), exp(-overline(t)_n/T)) \
  &quad+cal(E)_3^n+cal(E)_4^n-cal(E)_6^n.
$ <eq-correct-scalar-consistency>
Thus the original definitions of $cal(E)_5^n$ and $cal(E)_6^n$ require minus signs on the right-hand sides. The additional convection expression in @eq-correct-velocity-consistency is written out explicitly. On the two startup steps, the original consistency decompositions are unchanged.

In the split $cal(E)_4^n=cal(E)_(4,1)^n+cal(E)_(4,2)^n$, both denominators must be $exp(-overline(t)_n/T)$. The corrected split is
$
  cal(E)_(4,1)^n
  &=frac(b(tilde(bold(v))_h (t_n),bold(v)_h (overline(t)_n)-tilde(bold(v))_h (t_n),bold(v)_h (overline(t)_n)), exp(-overline(t)_n/T)), \
  cal(E)_(4,2)^n
  &=frac(b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),bold(v)_h (overline(t)_n)-overline(bold(v))_h (t_n)), exp(-overline(t)_n/T)).
$ <eq-scalar-split>
In particular, the estimate of $cal(E)_(4,2)^n$ uses the midpoint-average defect in its third argument.

The added convection expression has the required second-order size:
$
  & abs(
      lr([cosh(tau_n/(2T))-1])
      b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),bold(w)_h)
    ) \
  & quad<=C tau_n^2 lr(‖tilde(bold(v))_h (t_n)‖)_(bold(H)^1)^2
    lr(‖nabla bold(w)_h‖).
$ <eq-exponential-bound>
The exact semidiscrete velocity bounds used in the chapter therefore give the same consistency order for this term.

#pagebreak(weak: true)
= Integral remainder formulas <sec-remainders>

Replace the Taylor expressions in the proof of #raw("lemma:ns-consistency") by the following identities, using the original velocity and time variables. They hold as Bochner integral identities for the finite-element-valued velocity.

For the backward-Euler derivative defect,
$
  & overline(partial)_tau bold(v)_h (t_n)-partial_t bold(v)_h (t_n) \
  & quad=-frac(1, tau_n)integral_(t_(n-1))^(t_n)
    (s-t_(n-1))partial_(s s) bold(v)_h (s) dif s.
$ <eq-euler-kernel>
For the midpoint derivative defect,
$
  & overline(partial)_tau bold(v)_h (t_n)-partial_t bold(v)_h (overline(t)_n) \
  & quad=frac(1, 2tau_n)integral_(t_(n-1))^(overline(t)_n)
    (s-t_(n-1))^2 partial_(s s s) bold(v)_h (s) dif s \
  & quad quad+frac(1, 2tau_n)integral_(overline(t)_n)^(t_n)
    (t_n-s)^2 partial_(s s s) bold(v)_h (s) dif s.
$ <eq-derivative-kernel>
For the midpoint value minus the endpoint average,
$
  & bold(v)_h (overline(t)_n)-overline(bold(v))_h (t_n) \
  & quad=-frac(1, 2)integral_(t_(n-1))^(overline(t)_n)
    (s-t_(n-1))partial_(s s) bold(v)_h (s) dif s \
  & quad quad-frac(1, 2)integral_(overline(t)_n)^(t_n)
    (t_n-s)partial_(s s) bold(v)_h (s) dif s.
$ <eq-midpoint-kernel>
Finally, the extrapolation defect satisfies
$
  & tilde(bold(v))_h (t_n)-bold(v)_h (overline(t)_n) \
  & quad=-frac(tau_n, 2tau_(n-1))integral_(t_(n-2))^(t_(n-1))
    (s-t_(n-2))partial_(s s) bold(v)_h (s) dif s \
  & quad quad-integral_(t_(n-1))^(overline(t)_n)
    (overline(t)_n-s)partial_(s s) bold(v)_h (s) dif s.
$ <eq-extrapolation-kernel>
The backward-Euler derivative remainder and the midpoint-minus-average remainder have negative signs, and the extrapolation remainder has two negative contributions. Taking norms gives the corresponding estimates over the displayed intervals. The same scalar integral identities apply to $S_h (t)$. No vector-valued mean-value point is needed.

#pagebreak(weak: true)
= Error averages, testing and the nonlinear error estimate <sec-error>

Retain the original errors
$
  bold(e)_(bold(v))^n=bold(v)_h (t_n)-bold(v)_h^n,
  quad e_S^n=S_h (t_n)-S_h^n.
$ <eq-errors>
Immediately after #raw("eq:ns-error2"), the corrected averages and the original extrapolation are
$
  overline(bold(e))_(bold(v))^n & =frac(bold(e)_(bold(v))^n+bold(e)_(bold(v))^(n-1), 2), \
                overline(e)_S^n & =frac(e_S^n+e_S^(n-1), 2), \
     tilde(bold(e))_(bold(v))^n & =lr((1+r_n/2))bold(e)_(bold(v))^(n-1)
                                  -r_n/2 bold(e)_(bold(v))^(n-2).
$ <eq-error-averages>
The second velocity error in the average is the nodal error at $n-1$.

Testing the corrected velocity error equation with $2tau_n overline(bold(e))_(bold(v))^n$ gives the replacement for #raw("eq:ns-temp8"):
$
  & lr(‖bold(e)_(bold(v))^n‖)^2-lr(‖bold(e)_(bold(v))^(n-1)‖)^2
    +2tau_n lr(‖nabla overline(bold(e))_(bold(v))^n‖)^2 \
  & =2tau_n lr(
      (cal(E)_1^n+cal(E)_2^n-cal(E)_5^n+cal(F)_1^n,
        overline(bold(e))_(bold(v))^n)
    ) \
  & quad+2tau_n lr([cosh(tau_n/(2T))-1]) \
  & quad quad times b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),
      overline(bold(e))_(bold(v))^n).
$ <eq-error-energy>
The scalar equation in #raw("eq:ns-error2") is
$
  overline(partial)_tau e_S^n
  =-frac(1, T)overline(e)_S^n+cal(E)_3^n+cal(E)_4^n-cal(E)_6^n+cal(F)_2^n.
$ <eq-scalar-error>
In the velocity-residual estimates following #raw("eq:ns-temp8"), replace the occurrence of the scalar $cal(E)_6^n$ by the vector contribution $cal(E)_5^n$ and include the explicitly displayed additional convection term. The gradient index $2$ in those estimates is replaced by $n$.

The original nonlinear difference has the following weak expression for every $bold(w)_h in dot(bold(X))_h$:
$
  lr((cal(F)_1^n,bold(w)_h)) & =-frac(overline(S)_h (t_n), exp(-overline(t)_n/T))
                               b(tilde(bold(e))_(bold(v))^n,tilde(bold(v))_h (t_n),bold(w)_h) \
                             & quad-frac(overline(S)_h (t_n), exp(-overline(t)_n/T))
                               b(tilde(bold(v))_h^n,tilde(bold(e))_(bold(v))^n,bold(w)_h) \
                             & quad-frac(overline(e)_S^n, exp(-overline(t)_n/T))
                               b(tilde(bold(v))_h^n,tilde(bold(v))_h^n,bold(w)_h).
$ <eq-nonlinear-difference>
This is the original decomposition written through $b$, with no change of velocity or error symbols.

In the estimate of the nonlinear term $cal(F)_1^n$ following #raw("eq:ns-temp8"), use the gradient norm of the test function. The second bound in #raw("lemma:b") gives the following inequality after absorbing the exponential scalar factors, bounded on $[0,T]$, into $C$.
$
  & abs(lr((cal(F)_1^n,overline(bold(e))_(bold(v))^n))) \
  & quad<=C lr(
      [
        lr(‖tilde(bold(v))_h (t_n)‖)_(bold(H)^1)^(1/2)
        lr(‖A_h tilde(bold(v))_h (t_n)‖)^(1/2)
        +lr(‖tilde(bold(v))_h^n‖)_(bold(H)^1)^(1/2)
        lr(‖A_h tilde(bold(v))_h^n‖)^(1/2)]
    ) \
  & quad quad times lr(‖tilde(bold(e))_(bold(v))^n‖)
    lr(‖nabla overline(bold(e))_(bold(v))^n‖) \
  & quad quad+C lr(‖tilde(bold(v))_h^n‖)
    lr(‖tilde(bold(v))_h^n‖)_(bold(H)^1)^(1/2)
    lr(‖A_h tilde(bold(v))_h^n‖)^(1/2) \
  & quad quad quad times abs(overline(e)_S^n)
    lr(‖nabla overline(bold(e))_(bold(v))^n‖).
$ <eq-gradient-correction>
#block(breakable: false)[
  Young's inequality, with the same numerical absorption constant as in the original proof, yields
  $
    & abs(lr((cal(F)_1^n,overline(bold(e))_(bold(v))^n))) \
    & quad<=frac(1, 16)lr(‖nabla overline(bold(e))_(bold(v))^n‖)^2 \
    & quad quad+C lr(
        [
          lr(‖tilde(bold(v))_h (t_n)‖)_(bold(H)^1)
          lr(‖A_h tilde(bold(v))_h (t_n)‖)
          +lr(‖tilde(bold(v))_h^n‖)_(bold(H)^1)
          lr(‖A_h tilde(bold(v))_h^n‖)]
      ) \
    & quad quad quad times lr(‖tilde(bold(e))_(bold(v))^n‖)^2 \
    & quad quad+C lr(‖tilde(bold(v))_h^n‖)^2
      lr(‖tilde(bold(v))_h^n‖)_(bold(H)^1)
      lr(‖A_h tilde(bold(v))_h^n‖)abs(overline(e)_S^n)^2.
  $ <eq-young>
]
The first term is absorbed into the CN dissipation in @eq-error-energy. The remaining factors retain the original exact and numerical velocity norms. For the extrapolated error, use directly
$
  lr(‖tilde(bold(e))_(bold(v))^n‖)^2 & <=2lr((1+r_n/2))^2 lr(‖bold(e)_(bold(v))^(n-1)‖)^2 \
                                     & quad+frac(r_n^2, 2)lr(‖bold(e)_(bold(v))^(n-2)‖)^2.
$ <eq-extrapolated-error>
Thus the local correction supplies the missing test gradient and the associated Young step in the notation of the original calculation.

= Further source-label replacements <sec-local>

The remaining local replacements can be incorporated directly into the source.

#block[
  #set text(size: 9.5pt)
  #set par(justify: false, leading: 0.38em)
  #table(
    columns: (0.34fr, 0.66fr),
    align: left + top,
    inset: (x: 5pt, y: 6pt),
    stroke: none,
    table.hline(stroke: 0.6pt),
    table.header([*Original location*], [*Replacement*]),
    table.hline(stroke: 0.4pt),
    [#raw("lemma:ns-consistency"), second startup step],
    [Use the scalar residuals $cal(E)_3^2$ and $cal(E)_4^2$.],
    [CN convection-defect estimates in the same proof],
    [Compare with $bold(v)_h (overline(t)_n)$, rather than $bold(v)_h (overline(t)_(n-1))$, and keep the test-function notation $bold(w)_h$.],
    [Estimate of $cal(E)_(4,2)^n$],
    [Use its actual third argument $bold(v)_h (overline(t)_n)-overline(bold(v))_h (t_n)$ and @eq-midpoint-kernel.],
    [Startup statement of #raw("lemma:ns-eun")],
    [Retain squares on the scalar-error energies $abs(e_S^1)^2$ and $abs(e_S^2)^2$.],
    [Substitution of #raw("eq:ns-temp5") and #raw("eq:ns-temp6")],
    [Include the multiplying time step: the contribution is $C t_2^(-1)tau_2^3$. Use $tau_2=tau_1$ and $t_2=2tau_2$.],
    [Final sum–integral comparison in §5.3],
    [Retain the fixed mesh-comparability constant.],
    [Final convergence statement in §5.3],
    [Evaluate the exact velocity at the grid time, giving $lr(‖bold(v)(t_n)-bold(v)_h^n‖)$ in place of the expression at an unspecified $t$.],
    table.hline(stroke: 0.6pt),
  )
]

The original smooth-data assumptions and graded mesh, including $alpha in (3/4,1)$, remain the setting of these corrections. All velocity, auxiliary-variable, error, operator and time-grid symbols above are those of Chapter 5.

#bibliography(bytes(bib-data.text), style: "springer-mathphys", title: [Reference])
