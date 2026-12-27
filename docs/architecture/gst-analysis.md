# GST stationary states and the scope of T-96

The comparison uses GST revision `279c56f8a410b6dffebd0e93d9bed243ab52bd25ad6cda011e131b0407010608`,
`canon/stationary-state/ru.md` and `goal:stationary-state:t96-coherence`.
The V4 regression covers three conditional inferences and one finite countermodel.
The matrix proof and the correspondence with the Lean definitions remain open in Verum.

## Domain and hypotheses

Fix a basis and write $A=\Gamma,\ Y=\varphi(A),\ U=uI,\ L=\mathcal L_0(A)$.
The physical statement has a density matrix on $\mathbb C^7$, a state-valued
self-model and $u=1/7$. Full stationarity means $L+a(Y-A)=0$ at $A$.
Fixedness $Y=A$ makes the feedback term vanish. A fixed state is stationary exactly
when $L=0$. An inactive rate can also suppress feedback without fixedness.

The Lean development uses arbitrary finite size $n$, entries in $C$, a
scalar type $R$ with a positivity predicate, and explicit parameters
`Scalar`, `OrderedScalar` and `Scalars`. These provide, among other laws,
cancellation for nonzero multipliers, a positive inverse for positive scalars,
an injective additive and multiplicative embedding $E:R\to C$ preserving zero,
conjugation, squared modulus and a nonzero commutator coefficient $J$.
The table records the additional inputs to each step. Normalization means
$\sum_{i=1}^n u=1$ and $\operatorname{tr}A=1$. The special balance equation is

$$
J[H,A]+E(\alpha)\operatorname{off}(A)=E(a)(Y-A).
$$

In the physical application $J=i$ and $H$ is Hermitian. The algebraic argument
requires neither Hermiticity of $H$ nor positive semidefiniteness of $A$.
Connectivity means reachability of every ordered pair via nonzero off-diagonal
entries of $H$. Set $q=\Vert\operatorname{off}(A)\Vert_{\rm HS}^2$,
$g=\operatorname{tr}(AY)-\operatorname{tr}(AA)$.

| Lean step in GST.Equilibrium | Hypotheses | Conclusion and current Verum scope |
|---|---|---|
| uniform_stationary | Special field at $U$, $a=0$ or $Y=U$ | Stationary. For a general field the baseline must also vanish at $U$. Matrix step open. |
| t96_purity | Normalization, Hermitian $A$, $A\ne U$ | $\operatorname{tr}(AA)-u=E(e)$ for $e=\VertA-U\Vert_{\rm HS}^2>0$. Independent of stationarity. Open. |
| t96_feedback | Full pointwise stationarity, $A\ne U$, zero baseline at this point implies $A=U$, $a=0$ or $a>0$ | $a>0$ and $Y\ne A$. Conditional source proof below. |
| diagonal_uniform, coherence_positive | Normalization, special balance, connected $H$, diagonal $A$ implies diagonal $Y$ | A diagonal solution equals $U$ by propagation along edges. Hence $A\ne U$ implies $q>0$. Conditional derivation below. |
| trace_balance | Special balance, Hermitian $A$ | $E(\alpha q)=E(a)g$ by trace cyclicity and the off-diagonal square norm. Open. |
| baseline_unique | Normalization, Hermitian $A$, connected $H$, $\alpha>0$, vanishing baseline | $A=U$ independently of the self-model. Open. |
| t96_coherence | Normalization, Hermitian $A$, special balance, connected $H$, $\alpha>0$, $a=0$ or $a>0$, diagonal preservation at $A$, $A\ne U$ | $a>0,\ Y\ne A,\ q>0,\ g=E(e)$ for some $e>0$. The coherence and positive witness steps have separate conditional proofs. Their full matrix instantiation remains open. |

The direct connected argument derives baseline uniqueness. The general feedback
argument consumes it. GST's four named premises thus serve different proof
paths. No row establishes existence, uniqueness or attraction of a nonuniform
equilibrium of the full field.

## Verum evidence

Run `cargo test --locked -j1 -p verum_source_proof --test gst_analysis --test gst_analysis_boundary -- --test-threads=1`
in a session-private Cargo target. The source tests live under
`crates/verum_source_proof/tests/gst_analysis/`. The harness validates the
worker report against the input, reassembles the closed Pi type and replays
the judgment through `verum-native/1`.

The additional [connected_coherence](../../crates/verum_source_proof/tests/gst_analysis_boundary.rs)
lemma assumes the off-diagonal balance already expanded for diagonal $A$.
If $A$ is diagonal, preservation gives diagonal $Y$. All off-diagonal
feedback terms vanish. Cancelling $J$ and the nonzero edge weight leaves
$A_{jj}=A_{ii}$. Directed reachability propagates this equality from an
arbitrary starting index $r$ to every index. The common product
$A_{rr}u$ can now be summed as either $A_{rr}\sum_i u$ or
$u\sum_i A_{ii}$. The two unit totals imply $A_{rr}=u$. Recognition
of the uniform matrix contradicts $A\ne U$. The explicit norm dichotomy
then gives $q>0$. This argument requires neither a positive feedback rate
nor a uniqueness hypothesis for the baseline.

Controls weaken connectivity, change a cancellation condition, break
diagonal preservation, alter the edge difference, duplicate either trace
or move nonuniformity to $Y$. Reusing the proof at the alternative
conclusion that $A$ is diagonal also fails native replay.

* `feedback.vr` uses `verum-source-pi-id/1` with dependent pairs
  (T6259, `d82369809`). The earlier GST replay pin predates that extension.
  The matrix and index carriers, entries, five zero laws, pointwise
  stationarity and the zero-baseline implication are explicit parameters.
  A polymorphic eliminator supplies the rate split. Negation maps into an
  abstract empty type with elimination into any result type. If $a=0$ or
  $Y=A$, substitution gives $L_{ij}=0$ for every $i,j$, contradicting
  nonuniformity. The result pairs positivity with a refutation of $Y=A$.
  Mutations change the baseline implication, rate split or refuted equality.
* `excess.vr` takes the embedded balance and positive $a,\alpha,q$.
  It constructs $e=a^{-1}(\alpha q)$ with positivity and $g=E(e)$.
  It uses positivity of multiplication and inversion, the left inverse and
  unit laws, associativity, commutativity, multiplicative embedding, and
  cancellation by images of positive factors. The last law is an explicit
  input here, derivable in Lean via injectivity, preservation of zero and
  nonzero cancellation. GST's `tests/Bridges.vr` starts with a scalar
  excess already supplied. Mutations change the sign premise or specify
  the wrong image for the gap.

### Dropping connectivity

Take $H=0,\ A=|0\rangle\langle0|,\ \varphi=\mathrm{id},\ \alpha=1$.
Then $A\ne U$, its commutator, off-diagonal part and feedback all vanish,
and $F(A)=0$ for **any** rate including zero. Purity is 1, coherence and
excess overlap are zero. Every diagonal state is a baseline equilibrium.
This is `cm:stationary-state:h-zero`. It defeats the connected argument
when connectivity is omitted. The independent uniqueness premise of the
general feedback lemma also fails.

`projector.vr` checks all 49 entries under `verum-source-finite/1`.
Boolean entries represent zero and one exactly in the two products
$(HA)_{ij}=H_{i0}\delta_{j0}$ and $(AH)_{ij}=\delta_{i0}H_{0j}$.
The complete graph Hamiltonian breaks commutation at $(0,1)$ even
though the state remains fixed. Switching the target to the second
projector breaks fixedness at $(0,0)$. The harness rechecks both native
counterexamples. A separate Rust calculation mirrors
`GSTSeams.StationaryState.h_zero_countermodel` with integer $B=7A$,
trace 7 and square trace 49. The finite proof checks the specialized entry
formulas. The integer calculation and their interpretation over complex
matrices are outside that proof.

## Provenance and remaining work

GST's `canon/replay-lock.json` records Lean 4.35.0/core for
`tests/Equilibrium.lean` (SHA-256
`9a5fd6c6be34140c09276e833e9dcb2ed757ffeb406281bb4ae64c5f052c76af`).
Run `bash tools/check_foundations.sh equilibrium` in that checkout.
The recorded axiom list is empty for `t96_feedback` and contains
`propext` and `Quot.sound` for the other five targets of that job.
This is provenance from GST, independent of the Verum regression.

The first missing links are concrete finite sums, extensional matrix equality,
the diagonal commutator expansion, cyclic trace and the squared-norm dichotomy. Concrete
real and complex instances, their order laws and a checked correspondence
between the two formalizations remain separate obligations. No numerical
error bound or dynamical convergence follows from these tests.

The proposed transfer `corr:t96-to-axi7` to `diakrisis:assemblies:04.T2`
remains open. For $\alpha_{\mathsf M}=\iota(\mathsf M)$, both sides of
$\rho(\alpha_{\mathsf M})\circ\iota\circ\rho\simeq\iota\circ\rho\circ\mathsf M$
need an interpretation in state dynamics, a proof of which consequences
it preserves and a separate reverse implication. Replacing this comparison
by $A=\varphi(A)$ at a nonuniform stationary state contradicts the
feedback lemma under baseline uniqueness.
