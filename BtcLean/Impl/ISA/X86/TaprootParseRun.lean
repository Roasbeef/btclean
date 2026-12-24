import BtcLean.Impl.ISA.SliceReg
import BtcLean.Impl.ISA.TaprootParsed
import BtcLean.Impl.ISA.X86.TaprootParse

/-!
  # The whole parse step of a Taproot signature in btcd on x86-64

  This module joins the instructions of parseTaprootSigAndPubKey with its
  calls. The function returns the signature without its hash type as a prefix
  of the slice that it got.

  Checked claims:
  * The function returns the hash type and the signature exactly if the parse
    step of the reference succeeds, and otherwise it returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code and the services of the parse step. -/
structure ParseTools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) (e fee most : Nat) : Prop where
  /-- Permitted addresses are canonical. -/
  user : Canonical p
  /-- The function and the functions that it calls. -/
  texts : ∀ t ∈ [(parse, btcdAMD64ParseTaprootSigAndPubKey),
    (btcdAMD64SchnorrParsePubKeyBase, btcdAMD64SchnorrParsePubKey),
    (btcdAMD64SchnorrSignatureParseBase, btcdAMD64SchnorrSignatureParse),
    (btcdAMD64ConvTBase, btcdAMD64ConvT)], Linked p I start t
  /-- The type of a script error. -/
  type : Constant p I start (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType)
  /-- The calls of the BIP340 package. -/
  schnorr : SchnorrCalls p lib H e most fee
  /-- The conversion of an error. -/
  errors : ErrorCalls p lib H e

/-- The heap that the parse step takes at most. -/
def parseCost (H : GoHeap) (fee : Nat) : Nat := fee + fee + H.charge 24

/-- The result registers of the parse step. -/
def Parsed (ptr cap : Word) (result : Option (UInt8 × List UInt8)) (r : Nat → Word) : Prop :=
  match result with
  | some (kind, _) => r 0 = ptr ∧ r 3 = 64 ∧ r 1 = cap ∧ r 7 = kind.toBitVec.zeroExtend 64 ∧
      r 6 = 0
  | none => r 6 ≠ 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link ptr len cap : Word}
  {D depth cost e fee most : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields}
  {key sig : List UInt8} {c : State → Prop}

/-- The conclusion for the frame of the function. -/
private def Ends (p : Permissions) (H : GoHeap) (sp g link ptr cap : Word) (depth : Nat)
    (I : Word → Prop) (start : Memory) (cost : Nat) (result : Option (UInt8 × List UInt8))
    (t : State) : Prop :=
  Runs link (sp + 72) g t ∧ Parsed ptr cap result t.regs ∧
    GoLocals writerAssert p H ⟨sp, depth, 120⟩ g I start start parseArea [] cost t.mem

private theorem Ends.of {t : State} {next : Nat} {result : Option (UInt8 × List UInt8)}
    (h : InParse p H sp g depth I start start c l cost s) (at_ : Leaves sp g link s t)
    (regs : Parsed ptr cap result t.regs) (le : cost ≤ next) :
    Ends p H sp g link ptr cap depth I start next result t := by
  refine ⟨at_.1, regs, ?_⟩
  rw [at_.2]
  exact (h.locals.forget (List.forall_mem_nil _)).weaken le

/-- A signature of the wrong form ends with an error. -/
private theorem refuse (tools : ParseTools p lib H I start e fee most)
    (h : InParse p H sp g depth I start start (Runs (parse + 151) sp g) (split link ptr len cap)
      cost s)
    (deep : 8 + e ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (room : cost + H.charge 24 ≤ H.room start) :
    Served p lib (Ends p H sp g link ptr cap depth I start (cost + H.charge 24) none) s := by
  have code := tools.texts _ (.head _)
  refine .block (parseError tools.user h (by omega) code) fun t ⟨ht, t0, t3⟩ => ?_
  refine ht.convert (tools.texts _ (by simp)) tools.type tools.errors deep t0 t3 (by decide)
    (by decide) (of_decide_eq_true rfl) (by decide) room fun u hu => ?_
  exact .block (parseLeave tools.user hu code (.head _) canonical) fun v ⟨at_, error⟩ =>
    .done (.of hu at_ error (Nat.le_refl _))

/-- After a good key the function parses the signature. -/
private theorem select (tools : ParseTools p lib H I start e fee most)
    (h : InParse p H sp g depth I start start (Runs (parse + 43) sp g) (split link ptr len cap)
      cost s)
    (good : s.regs 3 = 0) (parses : Schnorr.keyParses key = true)
    (slice : SliceReg (fun x => p.readable x ∧ I x) start ptr len cap sig)
    (short : sig.length ≤ most) (deep : 8 + e ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (room : cost + fee + H.charge 24 ≤ H.room start) :
    Served p lib (Ends p H sp g link ptr cap depth I start (cost + fee + H.charge 24)
      (parsed key sig)) s := by
  have user := tools.user
  have code := tools.texts _ (.head _)
  have weak {result : Option (UInt8 × List UInt8)} {t : State}
      (h : Ends p H sp g link ptr cap depth I start (cost + H.charge 24) result t) :
      Ends p H sp g link ptr cap depth I start (cost + fee + H.charge 24) result t :=
    ⟨h.1, h.2.1, h.2.2.weaken (by omega)⟩
  have lens {n : Nat} (small : n < 2 ^ 64) : len = word n ↔ sig.length = n := by
    rw [slice.size]
    refine ⟨fun eq => ?_, fun eq => by rw [eq]⟩
    have := congrArg BitVec.toNat eq
    rwa [slice.small, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
  by_cases l64 : sig.length = 64
  · rw [parsed_short l64, parses, Bool.true_and]
    refine .block (parseShort user h code good (by omega) ((lens (by decide)).mpr l64))
      fun t ⟨ht, t0, t3, t1⟩ => ?_
    have start' := ht.run.enter (d := e) (slots := 32)
      (code := btcdAMD64SchnorrSignatureParse) ht.locals.frame (tools.texts _ (by simp)) deep
      (by decide)
    have arg := slice.arg start'.frame (Nat.le_refl _) (Nat.le_refl _)
    refine (tools.schnorr.sig I start sig t start'
      (by
        rw [t0, t3, t1, show (64 : Word) = len from ((lens (by decide)).mpr l64).symm]
        exact arg) short
      (by have := ht.locals.effect.grown.room; omega)).run fun u ⟨back, error, effect⟩ => ?_
    have hu := ht.reply (by omega) back effect (of_decide_eq_true rfl) (by decide) (by decide)
    refine .block (parseShortEnd user hu code canonical) fun v ⟨at_, regs⟩ =>
      .done (.of hu at_ ?_ (by omega))
    by_cases ok : u.regs 0 = 0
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
    have access : UserSpan p.readable (ptr + 64) 1 :=
      user.read ((slice.span.field 64 1 (by omega)).mono fun _ h => h.1)
    rw [parsed_long l65]
    by_cases zero : sig[64] = 0
    · rw [ite_eq_right fun h => h.1 zero]
      exact .block (parseZero user h code good ((lens (by decide)).mpr l65) access
        (by rw [byte, zero]; rfl)) fun t ht =>
          (refuse tools ht deep canonical (by omega)).mono fun _ => weak
    refine .block (parseLong user h code good (by omega) ((lens (by decide)).mpr l65) access byte
      zero) fun t ⟨ht, t0, t3, t1⟩ => ?_
    have start' := ht.run.enter (d := e) (slots := 32)
      (code := btcdAMD64SchnorrSignatureParse) ht.locals.frame (tools.texts _ (by simp)) deep
      (by decide)
    have arg := (slice.take 64 (by omega)).arg start'.frame (Nat.le_refl _) (Nat.le_refl _)
    refine (tools.schnorr.sig I start (sig.take 64) t start'
      (by rw [t0, t3, t1]; exact arg) (by rw [List.length_take]; omega)
      (by have := ht.locals.effect.grown.room; omega)).run fun u ⟨back, error, effect⟩ => ?_
    have hu := ht.reply (by omega) back effect (of_decide_eq_true rfl) (by decide) (by decide)
    refine .block (parseLongEnd user hu code canonical) fun v ⟨at_, regs⟩ =>
      .done (.of hu at_ ?_ (by omega))
    by_cases ok : u.regs 0 = 0
    · rw [ite_eq_left ok] at regs
      rw [ite_eq_left ⟨zero, parses, error.mp ok⟩]
      exact regs
    rw [ite_eq_right ok] at regs
    rw [ite_eq_right fun yes => ok (error.mpr yes.2.2)]
    exact regs
  rw [parsed_other l64 l65]
  exact .block (parseLength user h code good (fun eq => l64 ((lens (by decide)).mp eq))
    fun eq => l65 ((lens (by decide)).mp eq)) fun t ht =>
      (refuse tools ht deep canonical (by omega)).mono fun _ => weak

/-- parseTaprootSigAndPubKey returns the result of the parse step. -/
theorem parseRun (tools : ParseTools p lib H I s.mem e fee most)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 0) (s.regs 3) (s.regs 1) key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 7) (s.regs 6) (s.regs 8) sig)
    (short : key.length ≤ most ∧ sig.length ≤ most) (full : key.length = 32 → s.regs 0 ≠ 0)
    (call : Calls parse link S g s) (frame : GoFrame p H ⟨S, D, 48⟩ g I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 80 ≤ D)
    (room : parseCost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Runs link S g t ∧
      Parsed (s.regs 7) (s.regs 8) (parsed key sig) t.regs ∧
      GoEffect p writerAssert H S [(S, 48)] (parseCost H fee) s.mem t.mem) s := by
  unfold parseCost at room ⊢
  have user := tools.user
  have code := tools.texts _ (.head _)
  have empty : GoLocals writerAssert p H ⟨S, D, 48⟩ g I s.mem s.mem [(0, 48)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine Served.mono (post := Ends p H (S - word 72) g link (s.regs 7) (s.regs 8) (D - 72) I s.mem
    (fee + fee + H.charge 24) (parsed key sig)) ?_
    fun t ⟨tr, regs, locals⟩ => ⟨?_, regs, ?_⟩
  · refine Served.block (parseEnter user code empty (by omega) call ⟨rfl, rfl, rfl⟩)
      fun t ⟨ht, t0, t3, t1⟩ => ?_
    have start' := ht.run.enter (d := e) (slots := 32)
      (code := btcdAMD64SchnorrParsePubKey) ht.locals.frame (tools.texts _ (by simp)) (by omega)
      (by decide)
    have arg := keys.arg start'.frame (Nat.le_refl _) (Nat.le_refl _)
    refine (tools.schnorr.key I s.mem key t start' (by rw [t0, t3, t1]; exact arg) short.1
      (by rw [t0]; exact full)
      (by have := ht.locals.effect.grown.room; omega)).run fun u ⟨back, error, effect⟩ => ?_
    have hu := ht.reply (by omega) back effect (of_decide_eq_true rfl) (by decide) (by decide)
    by_cases ok : u.regs 3 = 0
    · refine (select tools hu ok (error.mp ok) sigs short.2 (by omega) call.canonical
        (by omega)).mono fun v ⟨a, b, locals⟩ => ⟨a, b, locals.weaken (by omega)⟩
    rw [parsed_key (by simpa using fun yes => ok (error.mpr yes))]
    exact Served.block (parseKeyFail user hu code ok (by field_mem) call.canonical)
      fun v ⟨at_, regs⟩ => .done (.of hu at_ regs (by omega))
  · rwa [show S - word 72 + 72 = S from BitVec.sub_add_cancel _ _] at tr
  have done : GoEffect p writerAssert H S (GoLocals.parts ⟨S, D, 48⟩ [(0, 48)]) _ s.mem t.mem :=
    (closed (k := 72) (T := 48) (area := [(0, 48)]) locals frame (by omega)).effect
  rwa [show GoLocals.parts ⟨S, D, 48⟩ [(0, 48)] = [(S, 48)] from
    congrArg (fun a => [(a, 48)]) (BitVec.add_zero S)] at done

end BtcLean.Impl.ISA.X86.Taproot
