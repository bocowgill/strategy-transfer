# Claim-level literature and novelty audit

The mathematical entry concerns local proofs of disjunctions of actual
victory and nonloss thresholds for two directed games, a characterization
by bounded winning deadlines, and a sharp numerical cap for composing such
proofs through a common game. It uses established techniques in alternating
simulation, progress measures and game semantics. This audit maps specific
formal statements to closely related primary sources. A priority claim
would require further specialist review.

## Alternating simulation and progress

Rajeev Alur, Thomas A. Henzinger, Orna Kupferman and Moshe Y. Vardi,
[Alternating Refinement Relations](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf)
(CONCUR 1998), §3, define alternating simulation on alternating transition
systems and give a comparison-game interpretation on pairs of states.
Their quantifiers distinguish the powers of the selected agents from
those of their environment. They also establish a polynomial decidability
result for the finite simulation problem. Contravariant move coverage and
comparison games are foundational prior art. Our certificate uses a
choice of coordinate followed by an advance in exactly that coordinate,
with separate victory and nonloss thresholds. The result makes no
algorithmic simulation-computation claim.

Gilles Geeraerts, Joël Goossens, Thi-Van-Anh Nguyen and Amélie Stainer,
[Synthesising Succinct Strategies in Safety Games with an Application to Real-time Scheduling](https://verif.ulb.ac.be/ggeeraer/papers/reach-synth.pdf)
(Theoretical Computer Science 2018), §4, Definition 1, give a turn-based
alternating simulation on a finite game and use it for succinct safety
strategies, with reachability duals. This is a direct antecedent of the
matching conditions underlying our repair rule. Their antichain
representation and algorithms address explicit finite game solving. The
present statements allow both players to avoid a loss, include independent
unboundedly branching games, and characterize a separate residual-rank
bound. They make no assertion of a succinct strategy algorithm.

Marcin Jurdziński,
[Small Progress Measures for Solving Parity Games](https://www.dcs.warwick.ac.uk/~mju/Papers/Jur00-STACS.pdf)
(STACS 2000), Definition 6 and Corollaries 7–8, gives local progress
measures with existential choice and universal hostile coverage and
connects their values to winning regions. This is strong precedent for
rank certificates. Our scalar rank is charged asymmetrically on
victory coordinates and is allowed to reset on nonloss coordinates.
The exact mixed-cap deadline characterization and the numerical
composition theorem are specific to that rule. No innovation is
claimed for the use of descent ranks themselves.

## Asynchronous matching and repairs

Panagiotis Manolios, Kedar S. Namjoshi and Robert Sumners,
[Linking Theorem Proving and Model-Checking with Well-Founded Bisimulation](https://kedar-namjoshi.github.io/papers/Manolios-Namjoshi-Sumners-CAV-1999.pdf)
(CAV 1999), Definition 2, characterize stuttering-equivalent transition
systems with local well-founded ranking conditions. In particular,
their local rule permits one side to advance while the other waits.
This is an important prior example of using ranks for asynchronous
comparison; its objects are labelled transition systems and its criterion
is equivalence under stuttering, rather than a disjunction of game
thresholds.

Sjoerd Cranen, Jeroen J. A. Keiren and Tim A. C. Willemse,
[Parity game reductions](https://doi.org/10.1007/s00236-017-0301-x)
(Acta Informatica 2018), §6.2, Definitions 13–14 and Proposition 4,
study governed stuttering equivalence for parity games. Their relational
and game characterizations cover forceable progress and prevent silent
divergence. Asynchronous two-game comparisons with progress obligations
are therefore already established in a game setting. The particular
repair rule here is an implication between terminal-win and nonloss
thresholds, uses a height bound for unmatched target moves and compiles
to an explicit scalar-rank certificate with bound 2h+2. A general
stuttering-bisimulation or parity-game characterization is outside the
standalone claim.

## Comparisons and interaction through an intermediate game

Urban Larsson, Richard J. Nowakowski and Carlos P. Santos,
[Absolute combinatorial game theory](https://arxiv.org/abs/1606.01975),
and the same authors,
[When game comparison becomes play: Absolutely Categorical Game Theory](https://arxiv.org/pdf/1609.02764)
(2016), §3, Definition 3.3 and Lemmas 3.4–3.5 of the latter, develop
local comparison and composition of maintenance strategies for
terminating combinatorial games in suitable universes. A strategy in
each of two comparison games yields a strategy on the outside games
by responding through the shared middle game until a visible action
emerges. Finiteness of that middle game is used in their construction.
This is a particularly close antecedent of the logical and local
composition of our certificates.

Furio Honsell, Marina Lenisa and Rekha Redamalla,
[Equivalences and Congruences on Infinite Conway Games](https://www.numdam.org/item/ITA_2012__46_2_231_0.pdf)
(RAIRO 2012, DOI 10.1051/ita/2012001), §4.1 and §4.1.1, pp. 247–249,
extend Conway game comparisons to infinite play with draws and analyze
composition via the middle game. They exhibit failure of arbitrary
nonlosing-strategy composition because the internal interaction might
continue indefinitely, and restrict to fair strategies or fair pairs
to restore closure. That obstacle and its general resolution by
progress are prior work. Our composition assumes specific complementary
middle demands, with one strict and one weak, and gives an explicit
nonincreasing combined residual on hidden transitions. Termination is
proved using the strict input rank, and the exact universal bound is
m max(1,n)+n including the case n=0. The latter claim is made for the
defined capped comparison calculus.

Pierre Clairambault,
[Bounding Linear Head Reduction and Visible Interaction through Skeletons](https://arxiv.org/pdf/1503.04034)
(LMCS 2015), §3.1.4, §3.2 and Proposition 3.3, bounds interaction
length under composition in Hyland–Ong game semantics. That work
uses bounded player views, visibility, arena depth and passive
interactions. It is especially relevant to quantitative composition.
Its numerical estimates concern the length of interactions with those
size/depth parameters rather than a residual rank measuring the number
of strict-coordinate moves between weak-coordinate advances. The two
metrics should not be conflated.

## Strategy stealing and draws

Greg Bodwin and Ofer Grossman,
[Strategy-Stealing is Non-Constructive](https://arxiv.org/pdf/1911.06907)
(2020), §1 and §3, establish computational hardness of finding winning
moves in certain strategy-stealing games. Symmetric Maker–Maker games
include draws, and the argument generally rules out a second-player
victory. The discussion of generalized strategy stealing in §3 views
the proof as a logical tautology induced by the game tree. The idea of
deducing a starting victory by a disjunction or role change is therefore
established. Our role-exchange and opening corollaries distinguish
victory from nonloss and give explicit sufficient local certificate
conditions. They provide no efficient opening-choice procedure.

## Assessment by formal claim

| Claim | Assessment |
| --- | --- |
| Controlled-invariant characterization of nonloss | Standard safety-game reasoning and inductive reachability. Included as a foundation. |
| Disjunction and threshold transfer | Related to alternating refinement and local comparison games. The combination of the four terminal-victory/nonloss threshold pairs with asynchronous rank charging is a specific formal rule. |
| Repair compilation and opening sufficient conditions | Close to well-founded alternating/stuttering simulation and strategy stealing. The exact rule and numerical compilation are substantiated, but broad conceptual priority is unwarranted. |
| Strict-cap equivalence and mixed-cap deadline equivalence | Specific semantic calibration of the asymmetric progress rule, including the necessary finite-deadline hypothesis. No identical statement was located in the consulted sources. |
| Composition with optimal universal cap m max(1,n)+n and arbitrary-memory normalization | Strongest narrow candidate. Hiding through a common game is established, and quantitative interaction bounds exist in other models. No matching cap law and matching family of alternating countdown witnesses was located for these exact definitions. |

The literature search used the terms alternating refinement, strategy
simulation, stuttering, governed stuttering, well-founded simulation,
progress measures, game comparison, fair composition, hiding, bounded
interaction length and generalized strategy stealing. The closest
precedents are Honsell–Lenisa–Redamalla's loopy-game composition
analysis and quantitative interaction analysis in game semantics;
a specialist should check further results on graded game comparisons
and simulation with explicit delay before assigning priority.

The recommended publication claim is the exact local rule and its
semantic and quantitative analysis, including the attainability theorem,
with clear credit for older comparison, progress and hiding methods.
No first-in-literature wording is justified from this targeted search.
All cited literature is background; the submitted Lean proofs do not
take those papers' theorems as additional assumptions.
