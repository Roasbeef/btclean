import BtcLean.Impl.ISA.RV64.TaprootParse
import BtcLean.Impl.ISA.SliceReg
import BtcLean.Impl.ISA.TaprootParsed

/-!
  # The whole parse step of a Taproot signature in btcd on RV64

  This module joins the instructions of parseTaprootSigAndPubKey with its
  calls. The function returns the signature without its hash type as a prefix
  of the slice that it got.

  Checked claims:
  * The function returns the hash type and the signature exactly if the parse
    step of the reference succeeds, and otherwise it returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code and the services of the parse step. -/
structure ParseTools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) (e fee most : Nat) : Prop where
  /-- The function and the functions that it calls. -/
  texts : ∀ t ∈ [(parse, btcdRV64ParseTaprootSigAndPubKey),
    (btcdRV64SchnorrParsePubKeyBase, btcdRV64SchnorrParsePubKey),
    (btcdRV64SchnorrSignatureParseBase, btcdRV64SchnorrSignatureParse),
    (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline),
    (btcdRV64ConvTBase, btcdRV64ConvT)], Linked p I start t
  /-- The type of a script error. -/
  type : Constant p I start (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType)
  /-- The calls of the BIP340 package. -/
  schnorr : SchnorrCalls p lib H e most fee
  /-- The conversion of an error. -/
  errors : ErrorCalls p lib H e

/-- The heap that the parse step takes at most. -/
def parseCost (H : GoHeap) (fee : Nat) : Nat := fee + fee + H.charge 24

/-- The result registers of the parse step. -/
def Parsed (ptr cap : Word) (result : Option (UInt8 × List UInt8)) (r : Nat → Word) : Prop :=
  match result with
  | some (kind, _) => r 10 = ptr ∧ r 11 = 64 ∧ r 12 = cap ∧ r 13 = kind.toBitVec.zeroExtend 64 ∧
      r 14 = 0
  | none => r 14 ≠ 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link ptr len cap : Word}
  {D depth cost e fee most : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields}
  {key sig : List UInt8}

/-- The conclusion for the frame of the function. -/
private def Ends (p : Permissions) (H : GoHeap) (sp g link ptr cap : Word) (depth : Nat)
    (I : Word → Prop) (start : Memory) (cost : Nat) (result : Option (UInt8 × List UInt8))
    (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + 64 ∧ t.regs 27 = g ∧ Parsed ptr cap result t.regs ∧
    GoLocals writerAssert p H ⟨sp, depth, 120⟩ g I start start parseArea [] cost t.mem

private theorem Ends.of {t : State} {next : Nat} {b : Word} {result : Option (UInt8 × List UInt8)}
    (h : InParse p H sp g depth I start start b l cost s) (at_ : Leaves sp g link s t)
    (regs : Parsed ptr cap result t.regs) (le : cost ≤ next) :
    Ends p H sp g link ptr cap depth I start next result t := by
  refine ⟨at_.1, at_.2.1, at_.2.2.1, regs, ?_⟩
  rw [at_.2.2.2]
  exact (h.locals.forget (List.forall_mem_nil _)).weaken le

/-- A signature of the wrong form ends with an error. -/
private theorem refuse (tools : ParseTools p lib H I start e fee most)
    (h : InParse p H sp g depth I start start (parse + 144) (split link ptr len cap) cost s)
    (deep : e ≤ depth) (even : link &&& ~~~1 = link) (room : cost + H.charge 24 ≤ H.room start) :
    Served p lib (Ends p H sp g link ptr cap depth I start (cost + H.charge 24) none) s := by
  have code := tools.texts _ (.head _)
  refine .block (parseError h code) fun t ⟨ht, t1, t10, t11⟩ => ?_
  refine ht.convert (tools.texts _ (by simp)) (tools.texts _ (by simp)) tools.type tools.errors deep
    t1 (by decide) t10 t11 (by decide) (by decide) (by decide) (of_decide_eq_true rfl)
    (by decide) room fun u hu => ?_
  exact .block (parseLeave hu code (.head _) even) fun v ⟨at_, error⟩ =>
    .done (.of hu at_ error (Nat.le_refl _))

/-- After a good key the function parses the signature. -/
private theorem select (tools : ParseTools p lib H I start e fee most)
    (h : InParse p H sp g depth I start start (parse + 60) (split link ptr len cap) cost s)
    (good : s.regs 11 = 0) (parses : Schnorr.keyParses key = true)
    (slice : SliceReg (fun x => p.readable x ∧ I x) start ptr len cap sig)
    (short : sig.length ≤ most) (deep : e ≤ depth) (even : link &&& ~~~1 = link)
    (room : cost + fee + H.charge 24 ≤ H.room start) :
    Served p lib (Ends p H sp g link ptr cap depth I start (cost + fee + H.charge 24)
      (parsed key sig)) s := by
  have code := tools.texts _ (.head _)
  have weak {result : Option (UInt8 × List UInt8)} {t : State}
      (h : Ends p H sp g link ptr cap depth I start (cost + H.charge 24) result t) :
      Ends p H sp g link ptr cap depth I start (cost + fee + H.charge 24) result t :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.weaken (by omega)⟩
  have lens {n : Nat} (small : n < 2 ^ 64) : len = word n ↔ sig.length = n := by
    rw [slice.size]
    refine ⟨fun eq => ?_, fun eq => by rw [eq]⟩
    have := congrArg BitVec.toNat eq
    rwa [slice.small, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
  by_cases l64 : sig.length = 64
  · rw [parsed_short l64, parses, Bool.true_and]
    refine .block (parseShort h code good ((lens (by decide)).mpr l64))
      fun t ⟨ht, t1, t10, t11, t12⟩ => ?_
    have arg := slice.arg ht.locals.frame (d := e) (top := 32) deep (by change 32 ≤ 120; decide)
    refine (tools.schnorr.sig I start sig t
      (ht.enter (tools.texts _ (by simp)) t1 (by decide) deep (by decide))
      (by
        rw [ht.stack, t10, t11, t12, show (64 : Word) = len from ((lens (by decide)).mpr l64).symm]
        exact arg) short
      (by have := ht.locals.effect.grown.room; omega)).run fun u ⟨back, error, effect⟩ => ?_
    have hu := ht.reply t1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
    refine .block (parseShortEnd hu code even) fun v ⟨at_, regs⟩ => .done (.of hu at_ ?_ (by omega))
    by_cases ok : u.regs 10 = 0
    · rw [ite_eq_left ok] at regs
      rw [ite_eq_left (error.mp ok)]
      exact ⟨regs.1, regs.2.1.trans ((lens (by decide)).mpr l64), regs.2.2.1, regs.2.2.2.1,
        regs.2.2.2.2⟩
    rw [ite_eq_right ok] at regs
    rw [ite_eq_right fun yes => ok (error.mpr yes)]
    exact regs
  by_cases l65 : sig.length = 65
  · have cell := slice.byte 64 (by omega)
    have byte : readLE s.mem (ptr + 64) 1 = sig[64].toBitVec.zeroExtend 64 := by
      have same := h.locals.frame.same (ptr + 64) (by
        have := (slice.span.2 64 (by omega)).2
        exact this)
      have cell : start (ptr + 64) = sig[64].toBitVec := cell
      rw [show readLE s.mem (ptr + 64) 1 = (s.mem (ptr + 64)).zeroExtend 64 by simp [readLE], same,
        cell]
    have access : DataAccess p.readable (ptr + 64) 1 :=
      ⟨Nat.mod_one _, (slice.span.field 64 1 (by omega)).mono fun _ h => h.1⟩
    rw [parsed_long l65]
    by_cases zero : sig[64] = 0
    · rw [ite_eq_right fun h => h.1 zero]
      exact .block (parseZero h code good ((lens (by decide)).mpr l65) access
        (by rw [byte, zero]; rfl)) fun t ht =>
          (refuse tools ht deep even (by omega)).mono fun _ => weak
    refine .block (parseLong h code good ((lens (by decide)).mpr l65) access byte zero)
      fun t ⟨ht, t1, t10, t11, t12⟩ => ?_
    have arg := (slice.take 64 (by omega)).arg ht.locals.frame (d := e) (top := 32) deep
      (by change 32 ≤ 120; decide)
    refine (tools.schnorr.sig I start (sig.take 64) t
      (ht.enter (tools.texts _ (by simp)) t1 (by decide) deep (by decide))
      (by rw [ht.stack, t10, t11, t12]; exact arg) (by rw [List.length_take]; omega)
      (by have := ht.locals.effect.grown.room; omega)).run fun u ⟨back, error, effect⟩ => ?_
    have hu := ht.reply t1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
    refine .block (parseLongEnd hu code even) fun v ⟨at_, regs⟩ => .done (.of hu at_ ?_ (by omega))
    by_cases ok : u.regs 10 = 0
    · rw [ite_eq_left ok] at regs
      rw [ite_eq_left ⟨zero, parses, error.mp ok⟩]
      exact regs
    rw [ite_eq_right ok] at regs
    rw [ite_eq_right fun yes => ok (error.mpr yes.2.2)]
    exact regs
  rw [parsed_other l64 l65]
  exact .block (parseLength h code good (fun eq => l64 ((lens (by decide)).mp eq))
    fun eq => l65 ((lens (by decide)).mp eq)) fun t ht =>
      (refuse tools ht deep even (by omega)).mono fun _ => weak

/-- parseTaprootSigAndPubKey returns the result of the parse step. -/
theorem parseRun (tools : ParseTools p lib H I s.mem e fee most)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 10) (s.regs 11) (s.regs 12) key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 13) (s.regs 14) (s.regs 15) sig)
    (short : key.length ≤ most ∧ sig.length ≤ most) (full : key.length = 32 → s.regs 10 ≠ 0)
    (pc : s.pc = parse) (frame : GoFrame p H ⟨s.regs 2, D, 56⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 64 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (room : parseCost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Parsed (s.regs 13) (s.regs 15) (parsed key sig) t.regs ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 48)] (parseCost H fee) s.mem t.mem)
      s := by
  unfold parseCost at room ⊢
  have code := tools.texts _ (.head _)
  have empty : GoLocals writerAssert p H ⟨s.regs 2, D, 56⟩ (s.regs 27) I s.mem s.mem [(8, 48)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine Served.mono (post := Ends p H (s.regs 2 - 64) (s.regs 27) (s.regs 1) (s.regs 13)
    (s.regs 15) (D - 64) I s.mem (fee + fee + H.charge 24) (parsed key sig)) ?_
    fun t ⟨tpc, t2, t27, regs, locals⟩ => ⟨⟨tpc, ?_, t27⟩, regs, ?_⟩
  · refine RV64.Served.block (parseEnter code empty (by omega) pc rfl rfl rfl ⟨rfl, rfl, rfl⟩)
      fun t ⟨ht, t1, t10, t11, t12⟩ => ?_
    have arg := keys.arg ht.locals.frame (d := e) (top := 32) (by dsimp only; omega)
      (by change 32 ≤ 120; decide)
    refine (tools.schnorr.key I s.mem key t
      (ht.enter (tools.texts _ (by simp)) t1 (by decide) (by omega) (by decide))
      (by rw [ht.stack, t10, t11, t12]; exact arg) short.1 (by rw [t10]; exact full)
      (by have := ht.locals.effect.grown.room; omega)).run fun u ⟨back, error, effect⟩ => ?_
    have hu := ht.reply t1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
    by_cases ok : u.regs 11 = 0
    · refine (select tools hu ok (error.mp ok) sigs short.2 (by omega) even (by omega)).mono
        fun v ⟨a, b, c, d, locals⟩ => ⟨a, b, c, d, locals.weaken (by omega)⟩
    rw [parsed_key (by simpa using fun yes => ok (error.mpr yes))]
    exact RV64.Served.block (parseKeyFail hu code ok (.tail _ (.tail _ (.tail _ (.head _)))) even)
      fun v ⟨at_, regs⟩ => .done (.of hu at_ regs (by omega))
  · rw [t2]
    exact BitVec.sub_add_cancel _ _
  exact (GoLocals.higher (k := 64) (a := ⟨s.regs 2, D, 56⟩) (area := [(8, 48)]) (l := []) locals
    frame (by dsimp only; omega)).effect

end BtcLean.Impl.ISA.RV64.Taproot
