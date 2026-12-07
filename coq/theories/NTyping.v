(** * A [Type]-valued copy of SepTT's typing judgements.

    The rules are exactly those of Typing.v. Derivations in [Type] can be
    eliminated into [Type], which the fundamental lemma of the logical
    relation needs (it builds families of reducibility packs). Every
    [Prop] derivation gives an inhabited [Type] one and conversely. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax Typing.

Inductive wfT : ctx -> Type :=
| Twf_nil : wfT nil
| Twf_var G A k : wfT G -> istyT G A k -> wfT (evar A k :: G)
| Twf_restr G P : wfT G -> wfT (erestr P :: G)
| Twf_crisp G A k : wfT G -> istyT (elock Mflat :: G) A k -> wfT (ecrisp A k :: G)
| Twf_lock G m : wfT G -> wfT (elock m :: G)

with istyT : ctx -> tm -> kind -> Type :=
| Tdecode G A k : typT G A (tsort k) (usort k) -> istyT G A k
| Tdecode_erased G A k : haspred G Pc -> typT (erestr Pe :: G) A (tsort k) (usort k) -> istyT G A k
| Tisty_wk G A k B k' : istyT G A k -> istyT G B k' -> istyT (evar B k' :: G) (wk A) k
| Tisty_wkr G P A k : istyT G A k -> istyT (erestr P :: G) A k
| Tisty_discharge G P A k : haspred G P -> istyT (erestr P :: G) A k -> istyT G A k
| Tisty_subst G A k B k' a : istyT (evar A k :: G) B k' -> typT G a A k -> istyT G (inst1 B a) k'
| Tisty_csubst G A k B k' a : istyT (ecrisp A k :: G) B k' -> typT (elock Mflat :: G) a A k -> istyT G (inst1 B a) k'

with typT : ctx -> tm -> tm -> kind -> Type :=
(* structural *)
| Tty_var G n A k : wfT G -> lookup G n A k -> typT G (tvar n) A k
| Tty_conv G a A B k : typT G a A k -> tyeqT G A B k -> typT G a B k
| Tty_wk G t A k B k' : typT G t A k -> istyT G B k' -> typT (evar B k' :: G) (wk t) (wk A) k
| Tty_wkr G P t A k : typT G t A k -> typT (erestr P :: G) t A k
| Tty_discharge G P t A k : haspred G P -> typT (erestr P :: G) t A k -> typT G t A k
(* universes *)
| Tty_typeform G i : wfT G -> typT G (tsort (kT i)) (tsort (kT (S i))) (usort (kT (S i)))
| Tty_ghostform G i : wfT G -> typT G (tsort (kG i)) (tsort (kT (S i))) (usort (kT (S i)))
| Tty_propform G : wfT G -> typT G (tsort kP) (tsort (kG 0)) (usort (kG 0))
| Tty_cumulT G A i : typT G A (tsort (kT i)) (usort (kT i)) -> typT G A (tsort (kT (S i))) (usort (kT (S i)))
| Tty_cumulG G A i : typT G A (tsort (kG i)) (usort (kG i)) -> typT G A (tsort (kG (S i))) (usort (kG (S i)))
| Tty_liftT G t A i : typT G t A (kT i) -> typT G t A (kT (S i))
| Tty_liftG G t A i : typT G t A (kG i) -> typT G t A (kG (S i))
| Tty_lowerT G t A i : typT G t A (kT (S i)) -> istyT G A (kT i) -> typT G t A (kT i)
| Tty_lowerG G t A i : typT G t A (kG (S i)) -> istyT G A (kG i) -> typT G t A (kG i)
(* dependent products *)
| Tty_piform G A B kA kB :
    typT G A (tsort kA) (usort kA) -> typT (evar A kA :: G) B (tsort kB) (usort kB) ->
    typT G (tpi kA kB A B) (tsort (kpi kA kB)) (usort (kpi kA kB))
| Tty_lam G A b B kA kB : istyT G A kA -> typT (evar A kA :: G) b B kB ->
    typT G (tlam kB A b) (tpi kA kB A B) (kpi kA kB)
| Tty_app G f a A B kA kB : typT G f (tpi kA kB A B) (kpi kA kB) -> typT G a A kA -> istyT (evar A kA :: G) B kB ->
    typT G (tapp kB f a) (inst1 B a) kB
(* unit and empty *)
| Tty_unitform G : wfT G -> typT G tunit (tsort kP) (usort kP)
| Tty_star G : wfT G -> typT G tstar tunit kP
| Tty_emptyform G : wfT G -> typT G tempty (tsort kP) (usort kP)
| Tty_exfalso G a B k : typT G a tempty kP -> istyT G B k -> typT G (texfalso k B a) B k
(* identity types *)
| Tty_idform G A a b k : typT G A (tsort k) (usort k) -> typT G a A k -> typT G b A k ->
    typT G (tid k A a b) (tsort (kT (lvl k))) (usort (kT (lvl k)))
| Tty_refl G A a k : istyT G A k -> typT G a A k -> typT G (trefl k a) (tid k A a a) (kT (lvl k))
| Tty_J G A B d a b e kA kB :
    istyT G A kA -> istyT (Jctx G A kA) B kB -> typT (evar A kA :: G) d (reflinst kA B) kB ->
    typT G a A kA -> typT G b A kA -> typT G e (tid kA A a b) (kT (lvl kA)) ->
    typT G (tJ kA kB A B d a b e) (inst3 B a b e) kB
| Tty_Hc G A a b e k :
    istyT (elock Mflat :: G) A k -> typT (elock Mflat :: G) a A k -> typT (elock Mflat :: G) b A k ->
    typT G e (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
    typT G (tH Pc k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))
| Tty_He G A a b e k :
    haspred G Pc ->
    istyT (elock Mflat :: G) A k -> typT (elock Mflat :: G) a A k -> typT (elock Mflat :: G) b A k ->
    typT G e (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
    typT G (tH Pe k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))
(* open modalities *)
| Tty_openform G P A k : typT (erestr P :: G) A (tsort k) (usort k) -> typT G (topen P k A) (tsort k) (usort k)
| Tty_box G P a A k : typT (erestr P :: G) a A k -> typT G (tbox P a) (topen P k A) k
| Tty_unbox G P a A k : typT G a (topen P k A) k -> haspred G P -> istyT G A k -> typT G (tunbox P a) A k
(* closed modalities *)
| Tty_closedform G P A k : typT G A (tsort k) (usort k) ->
    typT G (tclosed P k A) (tsort (kpred P (lvl k))) (usort (kpred P (lvl k)))
| Tty_cbox G P a A k : typT G a A k -> typT G (tcbox P a) (tclosed P k A) (kpred P (lvl k))
| Tty_letbox G A B a b k : istyT G A k ->
    typT G a (tclosed Pc k A) (kpred Pc (lvl k)) ->
    istyT (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kP ->
    typT (evar A k :: G) b (boxinst Pc B) kP -> typT G (tletbox Pc k kP A B a b) (inst1 B a) kP
(* the erased closed modality eliminates into any motive, provided the body
   is constant under the ♯-lock and the erased phase *)
| Tty_letboxE G A B a b k kC : istyT G A k ->
    typT G a (tclosed Pe k A) (kpred Pe (lvl k)) ->
    istyT (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
    typT (evar A k :: G) b (boxinst Pe B) kC ->
    tmeqT (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC ->
    typT G (tletbox Pe k kC A B a b) (inst1 B a) kC
(* erased values *)
| Tty_dummy G B i : haspred G Pe -> istyT G B (kG i) -> typT G (tdummy B) B (kG i)
(* irrelevant functions: an intersection over a domain of any sort; the
   family is constant under the ♯-lock and the contracted phase *)
| Tty_fallform G A B kA k :
    typT G A (tsort kA) (usort kA) -> typT (evar A kA :: G) B (tsort k) (usort k) ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typT G (tfall kA k A B) (tsort (kpi kA k)) (usort (kpi kA k))
| Tty_Lam G A b B kA k :
    istyT G A kA -> typT (evar A kA :: G) b B k ->
    tmeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typT G (tLam kA k A b) (tfall kA k A B) (kpi kA k)
| Tty_inst G f a A B kA k : typT G f (tfall kA k A B) (kpi kA k) -> typT G a A kA -> istyT (evar A kA :: G) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typT G (tinst k f a) (inst1 B a) k
(* the relevant unit *)
| Tty_unitTform G : wfT G -> typT G tunitT (tsort (kT 0)) (usort (kT 0))
| Tty_starT G : wfT G -> typT G tstarT tunitT (kT 0)
(* dependent pairs *)
| Tty_sigform G A B kA kB :
    typT G A (tsort kA) (usort kA) -> typT (evar A kA :: G) B (tsort kB) (usort kB) ->
    typT G (tsig kA kB A B) (tsort (ksig kA kB)) (usort (ksig kA kB))
| Tty_pair G A B a b kA kB : istyT G A kA -> istyT (evar A kA :: G) B kB -> typT G a A kA -> typT G b (inst1 B a) kB ->
    typT G (tpair kA kB a b) (tsig kA kB A B) (ksig kA kB)
| Tty_fst G A B p kA kB : typT G p (tsig kA kB A B) (ksig kA kB) -> istyT G A kA -> istyT (evar A kA :: G) B kB ->
    typT G (tfst kA kB p) A kA
| Tty_snd G A B p kA kB : typT G p (tsig kA kB A B) (ksig kA kB) -> istyT G A kA -> istyT (evar A kA :: G) B kB ->
    typT G (tsnd kA kB p) (inst1 B (tfst kA kB p)) kB
(* sums *)
| Tty_sumform G A B k : sumsort k -> typT G A (tsort k) (usort k) -> typT G B (tsort k) (usort k) ->
    typT G (tsum k A B) (tsort k) (usort k)
| Tty_inl G A B a k : sumsort k -> istyT G B k -> typT G a A k -> typT G (tinl k a) (tsum k A B) k
| Tty_inr G A B b k : sumsort k -> istyT G A k -> typT G b B k -> typT G (tinr k b) (tsum k A B) k
| Tty_case G A B C l r s k kC : sumsort k -> elimok k kC -> istyT G A k -> istyT G B k ->
    istyT (evar (tsum k A B) k :: G) C kC ->
    typT (evar A k :: G) l (subst (sinlI k) C) kC -> typT (evar B k :: G) r (subst (sinrI k) C) kC ->
    typT G s (tsum k A B) k -> typT G (tcase k kC A B C l r s) (inst1 C s) kC
(* the cohesive modalities *)
| Tty_flatform G A k : typT (elock Mflat :: G) A (tsort k) (usort k) -> typT G (tflat k A) (tsort k) (usort k)
| Tty_fint G A a k : istyT (elock Mflat :: G) A k -> typT (elock Mflat :: G) a A k -> typT G (tfint a) (tflat k A) k
| Tty_flet G A C M N k kC : istyT (elock Mflat :: G) A k -> istyT (evar (tflat k A) k :: G) C kC ->
    typT G M (tflat k A) k -> typT (ecrisp A k :: G) N (flatinst C) kC -> typT G (tflet kC k A C M N) (inst1 C M) kC
| Tty_sharpform G A k : typT G A (tsort k) (usort k) -> typT G (tsharp k A) (tsort k) (usort k)
| Tty_sint G A a k : istyT G A k -> typT (elock Msharp :: G) a A k -> typT G (tsint a) (tsharp k A) k
| Tty_sel G A M k : istyT (elock Mflat :: G) A k -> typT (elock Mflat :: G) M (tsharp k A) k -> typT G (tsel M) A k
(* transport that moves only validity: the family is constant under the
   ♯-lock and the contracted phase *)
| Tty_coe G A P x y e v kA k :
    istyT G A kA -> istyT (evar A kA :: G) P k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk P) (ren (upr S) P) k ->
    typT G x A kA -> typT G y A kA -> typT G e (tid kA A x y) (kT (lvl kA)) -> typT G v (inst1 P x) k ->
    typT G (tcoe kA k A P x y e v) (inst1 P y) k
(* the indexed join [∃(i : A). B]: the dual of [∀] *)
| Tty_existsform G A B kA k :
    typT G A (tsort kA) (usort kA) -> typT (evar A kA :: G) B (tsort k) (usort k) ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typT G (texists kA k A B) (tsort (kpi kA k)) (usort (kpi kA k))
| Tty_pack G A B a t kA k :
    istyT G A kA -> istyT (evar A kA :: G) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typT G a A kA -> typT G t (inst1 B a) k ->
    typT G (tpack kA k a t) (texists kA k A B) (kpi kA k)
| Tty_unpack G A B C c s kA k kC :
    istyT G A kA -> istyT (evar A kA :: G) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    istyT (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
    typT (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
    tmeqT (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    typT G s (texists kA k A B) (kpi kA k) ->
    typT G (tunpack kA k kC A B C c s) (inst1 C s) kC
(* substitution (admissible in the paper; primitive here, like weakening) *)
| Tty_subst G A k t B k' a : typT (evar A k :: G) t B k' -> typT G a A k -> typT G (inst1 t a) (inst1 B a) k'
(* crisp substitution: a term typed under a ♭-lock for a crisp variable *)
| Tty_csubst G A k t B k' a : typT (ecrisp A k :: G) t B k' -> typT (elock Mflat :: G) a A k ->
    typT G (inst1 t a) (inst1 B a) k'

with tyeqT : ctx -> tm -> tm -> kind -> Type :=
| Ttyeq_decode G A B k : tmeqT G A B (tsort k) (usort k) -> tyeqT G A B k
| Ttyeq_decode_erased G A B k : haspred G Pc -> tmeqT (erestr Pe :: G) A B (tsort k) (usort k) -> tyeqT G A B k
| Ttyeq_refl G A k : istyT G A k -> tyeqT G A A k
| Ttyeq_sym G A B k : tyeqT G A B k -> tyeqT G B A k
| Ttyeq_trans G A B C k : tyeqT G A B k -> tyeqT G B C k -> tyeqT G A C k
| Ttyeq_wkr G P A B k : tyeqT G A B k -> tyeqT (erestr P :: G) A B k
| Ttyeq_discharge G P A B k : haspred G P -> tyeqT (erestr P :: G) A B k -> tyeqT G A B k
| Ttyeq_wk G A B k C k' : tyeqT G A B k -> istyT G C k' -> tyeqT (evar C k' :: G) (wk A) (wk B) k
| Ttyeq_subst G A k B B' k' a : tyeqT (evar A k :: G) B B' k' -> typT G a A k -> tyeqT G (inst1 B a) (inst1 B' a) k'
| Ttyeq_csubst G A k B B' k' a : tyeqT (ecrisp A k :: G) B B' k' -> typT (elock Mflat :: G) a A k ->
    tyeqT G (inst1 B a) (inst1 B' a) k'

with tmeqT : ctx -> tm -> tm -> tm -> kind -> Type :=
(* structural *)
| Teq_refl' G a A k : typT G a A k -> tmeqT G a a A k
| Teq_sym G a b A k : tmeqT G a b A k -> tmeqT G b a A k
| Teq_trans G a b c A k : tmeqT G a b A k -> tmeqT G b c A k -> tmeqT G a c A k
| Teq_conv G a b A B k : tmeqT G a b A k -> tyeqT G A B k -> tmeqT G a b B k
| Teq_wk G a b A k B k' : tmeqT G a b A k -> istyT G B k' -> tmeqT (evar B k' :: G) (wk a) (wk b) (wk A) k
| Teq_wkr G P a b A k : tmeqT G a b A k -> tmeqT (erestr P :: G) a b A k
| Teq_discharge G P a b A k : haspred G P -> tmeqT (erestr P :: G) a b A k -> tmeqT G a b A k
(* cumulativity *)
| Teq_cumulT G A B i : tmeqT G A B (tsort (kT i)) (usort (kT i)) -> tmeqT G A B (tsort (kT (S i))) (usort (kT (S i)))
| Teq_cumulG G A B i : tmeqT G A B (tsort (kG i)) (usort (kG i)) -> tmeqT G A B (tsort (kG (S i))) (usort (kG (S i)))
| Teq_liftT G a b A i : tmeqT G a b A (kT i) -> tmeqT G a b A (kT (S i))
| Teq_liftG G a b A i : tmeqT G a b A (kG i) -> tmeqT G a b A (kG (S i))
| Teq_lowerT G a b A i : tmeqT G a b A (kT (S i)) -> istyT G A (kT i) -> tmeqT G a b A (kT i)
| Teq_lowerG G a b A i : tmeqT G a b A (kG (S i)) -> istyT G A (kG i) -> tmeqT G a b A (kG i)
(* contracted equality and irrelevance *)
| Teq_structural G a b A k : typT G a A k -> typT G b A k -> tmeqT (elock Msharp :: G) a b A k -> tmeqT G a b A k
| Teq_contracted_sharp G a b A k : typT (elock Msharp :: G) a A k -> typT (elock Msharp :: G) b A k ->
    tmeqT (erestr Pc :: elock Msharp :: G) a b A k -> tmeqT (elock Msharp :: G) a b A k
| Tprop_irr G a b A : haspred G Pc -> istyT G A kP -> typT G a A kP -> typT G b A kP -> tmeqT G a b A kP
| Tghost_irr G a b A i : haspred G Pe -> istyT G A (kG i) -> typT G a A (kG i) -> typT G b A (kG i) ->
    tmeqT G a b A (kG i)
(* computation rules *)
| Tpi_beta G A b B a kA kB : typT (evar A kA :: G) b B kB -> typT G a A kA ->
    tmeqT G (tapp kB (tlam kB A b) a) (inst1 b a) (inst1 B a) kB
| Tpi_eta G A B f g kA kB : istyT G A kA -> typT G f (tpi kA kB A B) (kpi kA kB) -> typT G g (tpi kA kB A B) (kpi kA kB) ->
    tmeqT (evar A kA :: G) (tapp kB (wk f) (tvar 0)) (tapp kB (wk g) (tvar 0)) B kB ->
    tmeqT G f g (tpi kA kB A B) (kpi kA kB)
| TJ_beta G A B d a kA kB :
    istyT G A kA -> istyT (Jctx G A kA) B kB -> typT (evar A kA :: G) d (reflinst kA B) kB -> typT G a A kA ->
    tmeqT G (tJ kA kB A B d a a (trefl kA a)) (inst1 d a) (inst3 B a a (trefl kA a)) kB
| TH_beta G P A a k : typT (elock Mflat :: G) a A k ->
    typT G (tH P k a (trefl k (tfint (tbox P a)))) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k)) ->
    tmeqT G (tH P k a (trefl k (tfint (tbox P a)))) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k))
(* [J] and [H] compute on any reflexivity: its argument and the right
   endpoint agree with the left endpoint at [¶ₑ], which is all that the
   type of [refl] says under [¶] (types are compared at [¶ₑ]). *)
| TJ_beta_refl G A B d a b x kA kB :
    istyT G A kA -> istyT (Jctx G A kA) B kB -> typT (evar A kA :: G) d (reflinst kA B) kB -> typT G a A kA ->
    typT G b A kA -> typT G (trefl kA x) (tid kA A a b) (kT (lvl kA)) -> tmeqT (erestr Pe :: G) a b A kA ->
    tmeqT G (tJ kA kB A B d a b (trefl kA x)) (inst1 d a) (inst3 B a b (trefl kA x)) kB
| TH_beta_refl G P A a b x k : typT (elock Mflat :: G) a A k ->
    typT G (tH P k a (trefl k x)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
    typT G (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
    tmeqT G (tH P k a (trefl k x)) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))
| Topen_beta G P a A k : typT G a A k -> haspred G P -> tmeqT G (tunbox P (tbox P a)) a A k
| Topen_eta G P a b A k : typT G a (topen P k A) k -> typT G b (topen P k A) k ->
    tmeqT (erestr P :: G) (tunbox P a) (tunbox P b) A k -> tmeqT G a b (topen P k A) k
| Tclosed_beta G A B a b k :
    typT G a A k -> istyT (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kP ->
    typT (evar A k :: G) b (boxinst Pc B) kP ->
    tmeqT G (tletbox Pc k kP A B (tcbox Pc a) b) (inst1 b a) (inst1 B (tcbox Pc a)) kP
| Tclosed_betaE G A B a b k kC :
    typT G a A k -> istyT (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
    typT (evar A k :: G) b (boxinst Pe B) kC ->
    tmeqT (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC ->
    tmeqT G (tletbox Pe k kC A B (tcbox Pe a) b) (inst1 b a) (inst1 B (tcbox Pe a)) kC
| Tfall_beta G A b B a kA k :
    istyT G A kA -> typT (evar A kA :: G) b B k ->
    tmeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typT G a A kA -> tmeqT G (tinst k (tLam kA k A b) a) (inst1 b a) (inst1 B a) k
| Tfall_eta G A B f g kA k : istyT G A kA ->
    typT G f (tfall kA k A B) (kpi kA k) -> typT G g (tfall kA k A B) (kpi kA k) ->
    tmeqT (evar A kA :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeqT G f g (tfall kA k A B) (kpi kA k)
| Tfall_irr G A B f a b kA k :
    typT (erestr Pc :: elock Msharp :: G) f (tfall kA k A B) (kpi kA k) ->
    istyT (evar A kA :: erestr Pc :: elock Msharp :: G) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr Pc :: elock Msharp :: G)
      (wk B) (ren (upr S) B) k ->
    typT (erestr Pc :: elock Msharp :: G) a A kA -> typT (erestr Pc :: elock Msharp :: G) b A kA ->
    tmeqT (erestr Pc :: elock Msharp :: G) (tinst k f a) (tinst k f b) (inst1 B a) k
(* congruence rules *)
| Tcong_pi G A A' B B' kA kB :
    tmeqT G A A' (tsort kA) (usort kA) -> tmeqT (evar A kA :: G) B B' (tsort kB) (usort kB) ->
    tmeqT G (tpi kA kB A B) (tpi kA kB A' B') (tsort (kpi kA kB)) (usort (kpi kA kB))
| Tcong_app G f f' a a' A B kA kB :
    tmeqT G f f' (tpi kA kB A B) (kpi kA kB) -> tmeqT G a a' A kA -> istyT (evar A kA :: G) B kB ->
    tmeqT G (tapp kB f a) (tapp kB f' a') (inst1 B a) kB
| Tcong_id G A A' a a' b b' k :
    tmeqT G A A' (tsort k) (usort k) -> tmeqT G a a' A k -> tmeqT G b b' A k ->
    tmeqT G (tid k A a b) (tid k A' a' b') (tsort (kT (lvl k))) (usort (kT (lvl k)))
| Tcong_lam G A A' b b' B kA kB : tyeqT G A A' kA -> tmeqT (evar A kA :: G) b b' B kB ->
    tmeqT G (tlam kB A b) (tlam kB A' b') (tpi kA kB A B) (kpi kA kB)
| Tcong_exfalso G B B' a a' k : tyeqT G B B' k -> tmeqT G a a' tempty kP -> tmeqT G (texfalso k B a) (texfalso k B' a') B k
| Tcong_refl G A a a' k : istyT G A k -> tmeqT G a a' A k -> tmeqT G (trefl k a) (trefl k a') (tid k A a a) (kT (lvl k))
| Tcong_J G A A' B B' d d' a a' b b' e e' kA kB :
    tyeqT G A A' kA -> tyeqT (Jctx G A kA) B B' kB -> tmeqT (evar A kA :: G) d d' (reflinst kA B) kB ->
    tmeqT G a a' A kA -> tmeqT G b b' A kA -> tmeqT G e e' (tid kA A a b) (kT (lvl kA)) ->
    tmeqT G (tJ kA kB A B d a b e) (tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB
| Tcong_Hc G A a a' b e e' k :
    istyT (elock Mflat :: G) A k -> typT (elock Mflat :: G) a A k -> typT (elock Mflat :: G) b A k ->
    tmeqT (elock Mflat :: G) a a' A k ->
    tmeqT G e e' (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
    tmeqT G (tH Pc k a e) (tH Pc k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))
| Tcong_He G A a a' b e e' k : haspred G Pc ->
    istyT (elock Mflat :: G) A k -> typT (elock Mflat :: G) a A k -> typT (elock Mflat :: G) b A k ->
    tmeqT (elock Mflat :: G) a a' A k ->
    tmeqT G e e' (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
    tmeqT G (tH Pe k a e) (tH Pe k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))
| Tcong_open G P A A' k : tmeqT (erestr P :: G) A A' (tsort k) (usort k) ->
    tmeqT G (topen P k A) (topen P k A') (tsort k) (usort k)
| Tcong_box G P a a' A k : tmeqT (erestr P :: G) a a' A k -> tmeqT G (tbox P a) (tbox P a') (topen P k A) k
| Tcong_unbox G P a a' A k : tmeqT G a a' (topen P k A) k -> haspred G P -> istyT G A k ->
    tmeqT G (tunbox P a) (tunbox P a') A k
| Tcong_closed G P A A' k : tmeqT G A A' (tsort k) (usort k) ->
    tmeqT G (tclosed P k A) (tclosed P k A') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k)))
| Tcong_cbox G P a a' A k : tmeqT G a a' A k -> tmeqT G (tcbox P a) (tcbox P a') (tclosed P k A) (kpred P (lvl k))
| Tcong_letbox G A A' B B' a a' b b' k : tyeqT G A A' k ->
    tyeqT (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B B' kP ->
    tmeqT G a a' (tclosed Pc k A) (kpred Pc (lvl k)) ->
    tmeqT (evar A k :: G) b b' (boxinst Pc B) kP ->
    tmeqT G (tletbox Pc k kP A B a b) (tletbox Pc k kP A' B' a' b') (inst1 B a) kP
| Tcong_letboxE G A A' B B' a a' b b' k kC : tyeqT G A A' k ->
    tyeqT (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B B' kC ->
    tmeqT G a a' (tclosed Pe k A) (kpred Pe (lvl k)) ->
    tmeqT (evar A k :: G) b b' (boxinst Pe B) kC ->
    tmeqT (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC ->
    tmeqT (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b') (ren (upr S) b') (wk (boxinst Pe B)) kC ->
    tmeqT G (tletbox Pe k kC A B a b) (tletbox Pe k kC A' B' a' b') (inst1 B a) kC
| Tcong_dummy G B B' i : haspred G Pe -> tyeqT G B B' (kG i) -> tmeqT G (tdummy B) (tdummy B') B (kG i)
| Tcong_fall G A A' B B' kA k :
    tmeqT G A A' (tsort kA) (usort kA) -> tmeqT (evar A kA :: G) B B' (tsort k) (usort k) ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
    tmeqT G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k))
| Tcong_Lam G A A' b b' B kA k : tyeqT G A A' kA -> tmeqT (evar A kA :: G) b b' B k ->
    tmeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
    tmeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b') (ren (upr S) b') (wk B) k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeqT G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k)
| Tcong_inst G f f' a a' A B kA k : tmeqT G f f' (tfall kA k A B) (kpi kA k) -> tmeqT G a a' A kA ->
    istyT (evar A kA :: G) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeqT G (tinst k f a) (tinst k f' a') (inst1 B a) k
(* the relevant unit, dependent pairs and sums *)
| TunitT_eta G a : typT G a tunitT (kT 0) -> tmeqT G a tstarT tunitT (kT 0)
| Tsig_beta1 G A B a b kA kB : istyT G A kA -> istyT (evar A kA :: G) B kB -> typT G a A kA -> typT G b (inst1 B a) kB ->
    tmeqT G (tfst kA kB (tpair kA kB a b)) a A kA
| Tsig_beta2 G A B a b kA kB : istyT G A kA -> istyT (evar A kA :: G) B kB -> typT G a A kA -> typT G b (inst1 B a) kB ->
    tmeqT G (tsnd kA kB (tpair kA kB a b)) b (inst1 B a) kB
| Tsig_eta G A B p kA kB : typT G p (tsig kA kB A B) (ksig kA kB) -> istyT G A kA -> istyT (evar A kA :: G) B kB ->
    tmeqT G p (tpair kA kB (tfst kA kB p) (tsnd kA kB p)) (tsig kA kB A B) (ksig kA kB)
| Tsum_beta_inl G A B C l r a k kC : sumsort k -> elimok k kC -> istyT G A k -> istyT G B k ->
    istyT (evar (tsum k A B) k :: G) C kC ->
    typT (evar A k :: G) l (subst (sinlI k) C) kC -> typT (evar B k :: G) r (subst (sinrI k) C) kC -> typT G a A k ->
    tmeqT G (tcase k kC A B C l r (tinl k a)) (inst1 l a) (inst1 C (tinl k a)) kC
| Tsum_beta_inr G A B C l r b k kC : sumsort k -> elimok k kC -> istyT G A k -> istyT G B k ->
    istyT (evar (tsum k A B) k :: G) C kC ->
    typT (evar A k :: G) l (subst (sinlI k) C) kC -> typT (evar B k :: G) r (subst (sinrI k) C) kC -> typT G b B k ->
    tmeqT G (tcase k kC A B C l r (tinr k b)) (inst1 r b) (inst1 C (tinr k b)) kC
| Tcong_sig G A A' B B' kA kB :
    tmeqT G A A' (tsort kA) (usort kA) -> tmeqT (evar A kA :: G) B B' (tsort kB) (usort kB) ->
    tmeqT G (tsig kA kB A B) (tsig kA kB A' B') (tsort (ksig kA kB)) (usort (ksig kA kB))
| Tcong_pair G A B a a' b b' kA kB : istyT G A kA -> istyT (evar A kA :: G) B kB ->
    tmeqT G a a' A kA -> tmeqT G b b' (inst1 B a) kB ->
    tmeqT G (tpair kA kB a b) (tpair kA kB a' b') (tsig kA kB A B) (ksig kA kB)
| Tcong_fst G A B p p' kA kB : tmeqT G p p' (tsig kA kB A B) (ksig kA kB) -> istyT G A kA -> istyT (evar A kA :: G) B kB ->
    tmeqT G (tfst kA kB p) (tfst kA kB p') A kA
| Tcong_snd G A B p p' kA kB : tmeqT G p p' (tsig kA kB A B) (ksig kA kB) -> istyT G A kA -> istyT (evar A kA :: G) B kB ->
    tmeqT G (tsnd kA kB p) (tsnd kA kB p') (inst1 B (tfst kA kB p)) kB
| Tcong_sum G A A' B B' k : sumsort k -> tmeqT G A A' (tsort k) (usort k) -> tmeqT G B B' (tsort k) (usort k) ->
    tmeqT G (tsum k A B) (tsum k A' B') (tsort k) (usort k)
| Tcong_inl G A B a a' k : sumsort k -> istyT G B k -> tmeqT G a a' A k -> tmeqT G (tinl k a) (tinl k a') (tsum k A B) k
| Tcong_inr G A B b b' k : sumsort k -> istyT G A k -> tmeqT G b b' B k -> tmeqT G (tinr k b) (tinr k b') (tsum k A B) k
| Tcong_case G A A' B B' C C' l l' r r' s s' k kC : sumsort k -> elimok k kC -> tyeqT G A A' k -> tyeqT G B B' k ->
    tyeqT (evar (tsum k A B) k :: G) C C' kC ->
    tmeqT (evar A k :: G) l l' (subst (sinlI k) C) kC -> tmeqT (evar B k :: G) r r' (subst (sinrI k) C) kC ->
    tmeqT G s s' (tsum k A B) k ->
    tmeqT G (tcase k kC A B C l r s) (tcase k kC A' B' C' l' r' s') (inst1 C s) kC
(* the cohesive modalities *)
| Tflat_beta G A C a N k kC : istyT (elock Mflat :: G) A k -> istyT (evar (tflat k A) k :: G) C kC ->
    typT (elock Mflat :: G) a A k -> typT (ecrisp A k :: G) N (flatinst C) kC ->
    tmeqT G (tflet kC k A C (tfint a) N) (inst1 N a) (inst1 C (tfint a)) kC
| Tsharp_beta G A a k : istyT (elock Mflat :: G) A k -> typT (elock Mflat :: G) a A k -> tmeqT G (tsel (tsint a)) a A k
| Tsharp_eta G A M k : istyT G A k -> typT G M (tsharp k A) k -> tmeqT G M (tsint (tsel M)) (tsharp k A) k
| Tcong_flat G A A' k : tmeqT (elock Mflat :: G) A A' (tsort k) (usort k) ->
    tmeqT G (tflat k A) (tflat k A') (tsort k) (usort k)
| Tcong_fint G A a a' k : istyT (elock Mflat :: G) A k -> tmeqT (elock Mflat :: G) a a' A k ->
    tmeqT G (tfint a) (tfint a') (tflat k A) k
| Tcong_flet G A A' C C' M M' N N' k kC : istyT (elock Mflat :: G) A k -> tyeqT (elock Mflat :: G) A A' k ->
    tyeqT (evar (tflat k A) k :: G) C C' kC ->
    tmeqT G M M' (tflat k A) k -> tmeqT (ecrisp A k :: G) N N' (flatinst C) kC ->
    tmeqT G (tflet kC k A C M N) (tflet kC k A' C' M' N') (inst1 C M) kC
| Tcong_sharp G A A' k : tmeqT G A A' (tsort k) (usort k) -> tmeqT G (tsharp k A) (tsharp k A') (tsort k) (usort k)
| Tcong_sint G A a a' k : istyT G A k -> tmeqT (elock Msharp :: G) a a' A k ->
    tmeqT G (tsint a) (tsint a') (tsharp k A) k
| Tcong_sel G A M M' k : istyT (elock Mflat :: G) A k -> tmeqT (elock Mflat :: G) M M' (tsharp k A) k ->
    tmeqT G (tsel M) (tsel M') A k
(* transport that moves only validity, and the indexed join *)
| Tcoe_irr G A P x y e v kA k :
    istyT (erestr Pc :: elock Msharp :: G) A kA -> istyT (evar A kA :: (erestr Pc :: elock Msharp :: G)) P k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr Pc :: elock Msharp :: G)) (wk P) (ren (upr S) P) k ->
    typT (erestr Pc :: elock Msharp :: G) x A kA -> typT (erestr Pc :: elock Msharp :: G) y A kA -> typT (erestr Pc :: elock Msharp :: G) e (tid kA A x y) (kT (lvl kA)) ->
    typT (erestr Pc :: elock Msharp :: G) v (inst1 P x) k ->
    tmeqT (erestr Pc :: elock Msharp :: G) (tcoe kA k A P x y e v) v (inst1 P y) k
| Tcong_coe G A A' P P' x x' y y' e e' v v' kA k :
    tyeqT G A A' kA -> tyeqT (evar A kA :: G) P P' k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk P) (ren (upr S) P) k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk P') (ren (upr S) P') k ->
    tmeqT G x x' A kA -> tmeqT G y y' A kA -> tmeqT G e e' (tid kA A x y) (kT (lvl kA)) ->
    tmeqT G v v' (inst1 P x) k ->
    tmeqT G (tcoe kA k A P x y e v) (tcoe kA k A' P' x' y' e' v') (inst1 P y) k
| Texists_beta G A B C c a t kA k kC :
    istyT G A kA -> istyT (evar A kA :: G) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    istyT (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
    typT (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
    tmeqT (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    typT G a A kA -> typT G t (inst1 B a) k ->
    tmeqT G (tunpack kA k kC A B C c (tpack kA k a t)) (inst2 c a t) (inst1 C (tpack kA k a t)) kC
| Texists_irr G A B a b t kA k :
    istyT (erestr Pc :: elock Msharp :: G) A kA -> istyT (evar A kA :: (erestr Pc :: elock Msharp :: G)) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr Pc :: elock Msharp :: G)) (wk B) (ren (upr S) B) k ->
    typT (erestr Pc :: elock Msharp :: G) a A kA -> typT (erestr Pc :: elock Msharp :: G) b A kA -> typT (erestr Pc :: elock Msharp :: G) t (inst1 B a) k ->
    tmeqT (erestr Pc :: elock Msharp :: G) (tpack kA k a t) (tpack kA k b t) (texists kA k A B) (kpi kA k)
| Tcong_exists G A A' B B' kA k :
    tmeqT G A A' (tsort kA) (usort kA) -> tmeqT (evar A kA :: G) B B' (tsort k) (usort k) ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
    tmeqT G (texists kA k A B) (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k))
| Tcong_pack G A B a a' t t' kA k :
    istyT G A kA -> istyT (evar A kA :: G) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeqT G a a' A kA -> tmeqT G t t' (inst1 B a) k ->
    tmeqT G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k)
| Tcong_unpack G A A' B B' C C' c c' s s' kA k kC :
    tyeqT G A A' kA -> tyeqT (evar A kA :: G) B B' k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
    tyeqT (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
    tmeqT (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
    tmeqT (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    tmeqT (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c') (ren (upr (upr S)) c') (ren (upr S) (subst (packI kA k) C)) kC ->
    tmeqT G s s' (texists kA k A B) (kpi kA k) ->
    tmeqT G (tunpack kA k kC A B C c s) (tunpack kA k kC A' B' C' c' s') (inst1 C s) kC
(* shape transparency. Under [¶ₑ] the codes of [○], [♭], [♯], [∀] and [∃]
   are those of their arguments ([∀] and [∃] at any point of the domain):
   the type-level rules under [¶] follow by Decode-Eq-Erased. Under the
   [♯]-lock and [¶] the canonical map between a validity-only former and
   its argument is the identity on terms: the destructor of the negative
   formers [○], [♯], [∀], the constructor of the positive ones [♭], [∃].
   There is no code-level rule under [¶] (it is inconsistent), and none
   without a phase. The typing of the right-hand side of the term-level
   rules is a presupposition (it follows from the type-level rules). *)
| Tst_open G A k : haspred G Pe -> typT G A (tsort k) (usort k) ->
    tmeqT G (topen Pc k A) A (tsort k) (usort k)
| Tst_flat G A k : haspred G Pe -> typT G A (tsort k) (usort k) ->
    tmeqT G (tflat k A) A (tsort k) (usort k)
| Tst_sharp G A k : haspred G Pe -> typT G A (tsort k) (usort k) ->
    tmeqT G (tsharp k A) A (tsort k) (usort k)
| Tst_fall G A B a kA k : haspred G Pe ->
    typT G A (tsort kA) (usort kA) -> typT (evar A kA :: G) B (tsort k) (usort k) ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typT G a A kA ->
    tmeqT G (tfall kA k A B) (inst1 B a) (tsort (kpi kA k)) (usort (kpi kA k))
| Tst_exists G A B a kA k : haspred G Pe ->
    typT G A (tsort kA) (usort kA) -> typT (evar A kA :: G) B (tsort k) (usort k) ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typT G a A kA ->
    tmeqT G (texists kA k A B) (inst1 B a) (tsort (kpi kA k)) (usort (kpi kA k))
| Tst_unbox G A r k :
    istyT (erestr Pc :: elock Msharp :: G) A k -> typT (erestr Pc :: elock Msharp :: G) r (topen Pc k A) k ->
    typT (erestr Pc :: elock Msharp :: G) r A k ->
    tmeqT (erestr Pc :: elock Msharp :: G) (tunbox Pc r) r A k
| Tst_sel G A M k :
    istyT (elock Mflat :: erestr Pc :: elock Msharp :: G) A k ->
    typT (elock Mflat :: erestr Pc :: elock Msharp :: G) M (tsharp k A) k ->
    typT (erestr Pc :: elock Msharp :: G) M A k ->
    tmeqT (erestr Pc :: elock Msharp :: G) (tsel M) M A k
| Tst_inst G A B g a kA k :
    typT (erestr Pc :: elock Msharp :: G) g (tfall kA k A B) (kpi kA k) ->
    typT (erestr Pc :: elock Msharp :: G) a A kA ->
    istyT (evar A kA :: erestr Pc :: elock Msharp :: G) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr Pc :: elock Msharp :: G)
      (wk B) (ren (upr S) B) k ->
    typT (erestr Pc :: elock Msharp :: G) g (inst1 B a) k ->
    tmeqT (erestr Pc :: elock Msharp :: G) (tinst k g a) g (inst1 B a) k
| Tst_fint G A a k :
    istyT (elock Mflat :: erestr Pc :: elock Msharp :: G) A k ->
    typT (elock Mflat :: erestr Pc :: elock Msharp :: G) a A k ->
    typT (erestr Pc :: elock Msharp :: G) a (tflat k A) k ->
    tmeqT (erestr Pc :: elock Msharp :: G) (tfint a) a (tflat k A) k
| Tst_pack G A B a t kA k :
    istyT (erestr Pc :: elock Msharp :: G) A kA -> istyT (evar A kA :: (erestr Pc :: elock Msharp :: G)) B k ->
    tyeqT (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr Pc :: elock Msharp :: G)) (wk B) (ren (upr S) B) k ->
    typT (erestr Pc :: elock Msharp :: G) a A kA -> typT (erestr Pc :: elock Msharp :: G) t (inst1 B a) k ->
    typT (erestr Pc :: elock Msharp :: G) t (texists kA k A B) (kpi kA k) ->
    tmeqT (erestr Pc :: elock Msharp :: G) (tpack kA k a t) t (texists kA k A B) (kpi kA k)
(* substitution *)
| Teq_subst G A k t u B k' a : tmeqT (evar A k :: G) t u B k' -> typT G a A k -> tmeqT G (inst1 t a) (inst1 u a) (inst1 B a) k'
| Teq_csubst G A k t u B k' a : tmeqT (ecrisp A k :: G) t u B k' -> typT (elock Mflat :: G) a A k ->
    tmeqT G (inst1 t a) (inst1 u a) (inst1 B a) k'.

Scheme wfT_rect' := Induction for wfT Sort Type
  with istyT_rect' := Induction for istyT Sort Type
  with typT_rect' := Induction for typT Sort Type
  with tyeqT_rect' := Induction for tyeqT Sort Type
  with tmeqT_rect' := Induction for tmeqT Sort Type.

Scheme wfT_ind' := Induction for wfT Sort Prop
  with istyT_ind' := Induction for istyT Sort Prop
  with typT_ind' := Induction for typT Sort Prop
  with tyeqT_ind' := Induction for tyeqT Sort Prop
  with tmeqT_ind' := Induction for tmeqT Sort Prop.
Combined Scheme tigtt_ind from wfT_ind', istyT_ind', typT_ind', tyeqT_ind', tmeqT_ind'.

Theorem T_to_P :
  (forall G, wfT G -> wf G) /\
  (forall G A k, istyT G A k -> isty G A k) /\
  (forall G t A k, typT G t A k -> typ G t A k) /\
  (forall G A B k, tyeqT G A B k -> tyeq G A B k) /\
  (forall G a b A k, tmeqT G a b A k -> tmeq G a b A k).
Proof.
  apply tigtt_ind; intros;
  [ eapply Typing.wf_nil; eassumption | eapply Typing.wf_var; eassumption | eapply Typing.wf_restr; eassumption | eapply Typing.wf_crisp; eassumption | eapply Typing.wf_lock; eassumption | eapply Typing.decode; eassumption | eapply Typing.decode_erased; eassumption | eapply Typing.isty_wk; eassumption | eapply Typing.isty_wkr; eassumption | eapply Typing.isty_discharge; eassumption | eapply Typing.isty_subst; eassumption | eapply Typing.isty_csubst; eassumption | eapply Typing.ty_var; eassumption | eapply Typing.ty_conv; eassumption | eapply Typing.ty_wk; eassumption | eapply Typing.ty_wkr; eassumption | eapply Typing.ty_discharge; eassumption | eapply Typing.ty_typeform; eassumption | eapply Typing.ty_ghostform; eassumption | eapply Typing.ty_propform; eassumption | eapply Typing.ty_cumulT; eassumption | eapply Typing.ty_cumulG; eassumption | eapply Typing.ty_liftT; eassumption | eapply Typing.ty_liftG; eassumption | eapply Typing.ty_lowerT; eassumption | eapply Typing.ty_lowerG; eassumption | eapply Typing.ty_piform; eassumption | eapply Typing.ty_lam; eassumption | eapply Typing.ty_app; eassumption | eapply Typing.ty_unitform; eassumption | eapply Typing.ty_star; eassumption | eapply Typing.ty_emptyform; eassumption | eapply Typing.ty_exfalso; eassumption | eapply Typing.ty_idform; eassumption | eapply Typing.ty_refl; eassumption | eapply Typing.ty_J; eassumption | eapply Typing.ty_Hc; eassumption | eapply Typing.ty_He; eassumption | eapply Typing.ty_openform; eassumption | eapply Typing.ty_box; eassumption | eapply Typing.ty_unbox; eassumption | eapply Typing.ty_closedform; eassumption | eapply Typing.ty_cbox; eassumption | eapply Typing.ty_letbox; eassumption | eapply Typing.ty_letboxE; eassumption | eapply Typing.ty_dummy; eassumption | eapply Typing.ty_fallform; eassumption | eapply Typing.ty_Lam; eassumption | eapply Typing.ty_inst; eassumption | eapply Typing.ty_unitTform; eassumption | eapply Typing.ty_starT; eassumption | eapply Typing.ty_sigform; eassumption | eapply Typing.ty_pair; eassumption | eapply Typing.ty_fst; eassumption | eapply Typing.ty_snd; eassumption | eapply Typing.ty_sumform; eassumption | eapply Typing.ty_inl; eassumption | eapply Typing.ty_inr; eassumption | eapply Typing.ty_case; eassumption | eapply Typing.ty_flatform; eassumption | eapply Typing.ty_fint; eassumption | eapply Typing.ty_flet; eassumption | eapply Typing.ty_sharpform; eassumption | eapply Typing.ty_sint; eassumption | eapply Typing.ty_sel; eassumption | eapply Typing.ty_coe; eassumption | eapply Typing.ty_existsform; eassumption | eapply Typing.ty_pack; eassumption | eapply Typing.ty_unpack; eassumption | eapply Typing.ty_subst; eassumption | eapply Typing.ty_csubst; eassumption | eapply Typing.tyeq_decode; eassumption | eapply Typing.tyeq_decode_erased; eassumption | eapply Typing.tyeq_refl; eassumption | eapply Typing.tyeq_sym; eassumption | eapply Typing.tyeq_trans; eassumption | eapply Typing.tyeq_wkr; eassumption | eapply Typing.tyeq_discharge; eassumption | eapply Typing.tyeq_wk; eassumption | eapply Typing.tyeq_subst; eassumption | eapply Typing.tyeq_csubst; eassumption | eapply Typing.eq_refl'; eassumption | eapply Typing.eq_sym; eassumption | eapply Typing.eq_trans; eassumption | eapply Typing.eq_conv; eassumption | eapply Typing.eq_wk; eassumption | eapply Typing.eq_wkr; eassumption | eapply Typing.eq_discharge; eassumption | eapply Typing.eq_cumulT; eassumption | eapply Typing.eq_cumulG; eassumption | eapply Typing.eq_liftT; eassumption | eapply Typing.eq_liftG; eassumption | eapply Typing.eq_lowerT; eassumption | eapply Typing.eq_lowerG; eassumption | eapply Typing.eq_structural; eassumption | eapply Typing.eq_contracted_sharp; eassumption | eapply Typing.prop_irr; eassumption | eapply Typing.ghost_irr; eassumption | eapply Typing.pi_beta; eassumption | eapply Typing.pi_eta; eassumption | eapply Typing.J_beta; eassumption | eapply Typing.H_beta; eassumption | eapply Typing.J_beta_refl; eassumption | eapply Typing.H_beta_refl; eassumption | eapply Typing.open_beta; eassumption | eapply Typing.open_eta; eassumption | eapply Typing.closed_beta; eassumption | eapply Typing.closed_betaE; eassumption | eapply Typing.fall_beta; eassumption | eapply Typing.fall_eta; eassumption | eapply Typing.fall_irr; eassumption | eapply Typing.cong_pi; eassumption | eapply Typing.cong_app; eassumption | eapply Typing.cong_id; eassumption | eapply Typing.cong_lam; eassumption | eapply Typing.cong_exfalso; eassumption | eapply Typing.cong_refl; eassumption | eapply Typing.cong_J; eassumption | eapply Typing.cong_Hc; eassumption | eapply Typing.cong_He; eassumption | eapply Typing.cong_open; eassumption | eapply Typing.cong_box; eassumption | eapply Typing.cong_unbox; eassumption | eapply Typing.cong_closed; eassumption | eapply Typing.cong_cbox; eassumption | eapply Typing.cong_letbox; eassumption | eapply Typing.cong_letboxE; eassumption | eapply Typing.cong_dummy; eassumption | eapply Typing.cong_fall; eassumption | eapply Typing.cong_Lam; eassumption | eapply Typing.cong_inst; eassumption | eapply Typing.unitT_eta; eassumption | eapply Typing.sig_beta1; eassumption | eapply Typing.sig_beta2; eassumption | eapply Typing.sig_eta; eassumption | eapply Typing.sum_beta_inl; eassumption | eapply Typing.sum_beta_inr; eassumption | eapply Typing.cong_sig; eassumption | eapply Typing.cong_pair; eassumption | eapply Typing.cong_fst; eassumption | eapply Typing.cong_snd; eassumption | eapply Typing.cong_sum; eassumption | eapply Typing.cong_inl; eassumption | eapply Typing.cong_inr; eassumption | eapply Typing.cong_case; eassumption | eapply Typing.flat_beta; eassumption | eapply Typing.sharp_beta; eassumption | eapply Typing.sharp_eta; eassumption | eapply Typing.cong_flat; eassumption | eapply Typing.cong_fint; eassumption | eapply Typing.cong_flet; eassumption | eapply Typing.cong_sharp; eassumption | eapply Typing.cong_sint; eassumption | eapply Typing.cong_sel; eassumption | eapply Typing.coe_irr; eassumption | eapply Typing.cong_coe; eassumption | eapply Typing.exists_beta; eassumption | eapply Typing.exists_irr; eassumption | eapply Typing.cong_exists; eassumption | eapply Typing.cong_pack; eassumption | eapply Typing.cong_unpack; eassumption | eapply Typing.st_open; eassumption | eapply Typing.st_flat; eassumption | eapply Typing.st_sharp; eassumption | eapply Typing.st_fall; eassumption | eapply Typing.st_exists; eassumption | eapply Typing.st_unbox; eassumption | eapply Typing.st_sel; eassumption | eapply Typing.st_inst; eassumption | eapply Typing.st_fint; eassumption | eapply Typing.st_pack; eassumption | eapply Typing.eq_subst; eassumption | eapply Typing.eq_csubst; eassumption ].
Qed.

Theorem P_to_T :
  (forall G, wf G -> inhabited (wfT G)) /\
  (forall G A k, isty G A k -> inhabited (istyT G A k)) /\
  (forall G t A k, typ G t A k -> inhabited (typT G t A k)) /\
  (forall G A B k, tyeq G A B k -> inhabited (tyeqT G A B k)) /\
  (forall G a b A k, tmeq G a b A k -> inhabited (tmeqT G a b A k)).
Proof.
  apply igtt_mut; intros; repeat match goal with H : inhabited _ |- _ => destruct H end; constructor;
  [ eapply Twf_nil; eassumption | eapply Twf_var; eassumption | eapply Twf_restr; eassumption | eapply Twf_crisp; eassumption | eapply Twf_lock; eassumption | eapply Tdecode; eassumption | eapply Tdecode_erased; eassumption | eapply Tisty_wk; eassumption | eapply Tisty_wkr; eassumption | eapply Tisty_discharge; eassumption | eapply Tisty_subst; eassumption | eapply Tisty_csubst; eassumption | eapply Tty_var; eassumption | eapply Tty_conv; eassumption | eapply Tty_wk; eassumption | eapply Tty_wkr; eassumption | eapply Tty_discharge; eassumption | eapply Tty_typeform; eassumption | eapply Tty_ghostform; eassumption | eapply Tty_propform; eassumption | eapply Tty_cumulT; eassumption | eapply Tty_cumulG; eassumption | eapply Tty_liftT; eassumption | eapply Tty_liftG; eassumption | eapply Tty_lowerT; eassumption | eapply Tty_lowerG; eassumption | eapply Tty_piform; eassumption | eapply Tty_lam; eassumption | eapply Tty_app; eassumption | eapply Tty_unitform; eassumption | eapply Tty_star; eassumption | eapply Tty_emptyform; eassumption | eapply Tty_exfalso; eassumption | eapply Tty_idform; eassumption | eapply Tty_refl; eassumption | eapply Tty_J; eassumption | eapply Tty_Hc; eassumption | eapply Tty_He; eassumption | eapply Tty_openform; eassumption | eapply Tty_box; eassumption | eapply Tty_unbox; eassumption | eapply Tty_closedform; eassumption | eapply Tty_cbox; eassumption | eapply Tty_letbox; eassumption | eapply Tty_letboxE; eassumption | eapply Tty_dummy; eassumption | eapply Tty_fallform; eassumption | eapply Tty_Lam; eassumption | eapply Tty_inst; eassumption | eapply Tty_unitTform; eassumption | eapply Tty_starT; eassumption | eapply Tty_sigform; eassumption | eapply Tty_pair; eassumption | eapply Tty_fst; eassumption | eapply Tty_snd; eassumption | eapply Tty_sumform; eassumption | eapply Tty_inl; eassumption | eapply Tty_inr; eassumption | eapply Tty_case; eassumption | eapply Tty_flatform; eassumption | eapply Tty_fint; eassumption | eapply Tty_flet; eassumption | eapply Tty_sharpform; eassumption | eapply Tty_sint; eassumption | eapply Tty_sel; eassumption | eapply Tty_coe; eassumption | eapply Tty_existsform; eassumption | eapply Tty_pack; eassumption | eapply Tty_unpack; eassumption | eapply Tty_subst; eassumption | eapply Tty_csubst; eassumption | eapply Ttyeq_decode; eassumption | eapply Ttyeq_decode_erased; eassumption | eapply Ttyeq_refl; eassumption | eapply Ttyeq_sym; eassumption | eapply Ttyeq_trans; eassumption | eapply Ttyeq_wkr; eassumption | eapply Ttyeq_discharge; eassumption | eapply Ttyeq_wk; eassumption | eapply Ttyeq_subst; eassumption | eapply Ttyeq_csubst; eassumption | eapply Teq_refl'; eassumption | eapply Teq_sym; eassumption | eapply Teq_trans; eassumption | eapply Teq_conv; eassumption | eapply Teq_wk; eassumption | eapply Teq_wkr; eassumption | eapply Teq_discharge; eassumption | eapply Teq_cumulT; eassumption | eapply Teq_cumulG; eassumption | eapply Teq_liftT; eassumption | eapply Teq_liftG; eassumption | eapply Teq_lowerT; eassumption | eapply Teq_lowerG; eassumption | eapply Teq_structural; eassumption | eapply Teq_contracted_sharp; eassumption | eapply Tprop_irr; eassumption | eapply Tghost_irr; eassumption | eapply Tpi_beta; eassumption | eapply Tpi_eta; eassumption | eapply TJ_beta; eassumption | eapply TH_beta; eassumption | eapply TJ_beta_refl; eassumption | eapply TH_beta_refl; eassumption | eapply Topen_beta; eassumption | eapply Topen_eta; eassumption | eapply Tclosed_beta; eassumption | eapply Tclosed_betaE; eassumption | eapply Tfall_beta; eassumption | eapply Tfall_eta; eassumption | eapply Tfall_irr; eassumption | eapply Tcong_pi; eassumption | eapply Tcong_app; eassumption | eapply Tcong_id; eassumption | eapply Tcong_lam; eassumption | eapply Tcong_exfalso; eassumption | eapply Tcong_refl; eassumption | eapply Tcong_J; eassumption | eapply Tcong_Hc; eassumption | eapply Tcong_He; eassumption | eapply Tcong_open; eassumption | eapply Tcong_box; eassumption | eapply Tcong_unbox; eassumption | eapply Tcong_closed; eassumption | eapply Tcong_cbox; eassumption | eapply Tcong_letbox; eassumption | eapply Tcong_letboxE; eassumption | eapply Tcong_dummy; eassumption | eapply Tcong_fall; eassumption | eapply Tcong_Lam; eassumption | eapply Tcong_inst; eassumption | eapply TunitT_eta; eassumption | eapply Tsig_beta1; eassumption | eapply Tsig_beta2; eassumption | eapply Tsig_eta; eassumption | eapply Tsum_beta_inl; eassumption | eapply Tsum_beta_inr; eassumption | eapply Tcong_sig; eassumption | eapply Tcong_pair; eassumption | eapply Tcong_fst; eassumption | eapply Tcong_snd; eassumption | eapply Tcong_sum; eassumption | eapply Tcong_inl; eassumption | eapply Tcong_inr; eassumption | eapply Tcong_case; eassumption | eapply Tflat_beta; eassumption | eapply Tsharp_beta; eassumption | eapply Tsharp_eta; eassumption | eapply Tcong_flat; eassumption | eapply Tcong_fint; eassumption | eapply Tcong_flet; eassumption | eapply Tcong_sharp; eassumption | eapply Tcong_sint; eassumption | eapply Tcong_sel; eassumption | eapply Tcoe_irr; eassumption | eapply Tcong_coe; eassumption | eapply Texists_beta; eassumption | eapply Texists_irr; eassumption | eapply Tcong_exists; eassumption | eapply Tcong_pack; eassumption | eapply Tcong_unpack; eassumption | eapply Tst_open; eassumption | eapply Tst_flat; eassumption | eapply Tst_sharp; eassumption | eapply Tst_fall; eassumption | eapply Tst_exists; eassumption | eapply Tst_unbox; eassumption | eapply Tst_sel; eassumption | eapply Tst_inst; eassumption | eapply Tst_fint; eassumption | eapply Tst_pack; eassumption | eapply Teq_subst; eassumption | eapply Teq_csubst; eassumption ].
Qed.

Lemma typT_typ G t A k : typT G t A k -> typ G t A k. Proof. apply T_to_P. Qed.
Lemma istyT_isty G A k : istyT G A k -> isty G A k. Proof. apply T_to_P. Qed.
Lemma tyeqT_tyeq G A B k : tyeqT G A B k -> tyeq G A B k. Proof. apply T_to_P. Qed.
Lemma tmeqT_tmeq G a b A k : tmeqT G a b A k -> tmeq G a b A k. Proof. apply T_to_P. Qed.
Lemma wfT_wf G : wfT G -> wf G. Proof. apply T_to_P. Qed.
