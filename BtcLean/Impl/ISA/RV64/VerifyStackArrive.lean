import BtcLean.Impl.ISA.RV64.VerifyStackExit
import BtcLean.Impl.ISA.RV64.VerifyStackHome

/-!
  # From the signature decision to VerifyScript's return

  The locking interpreter publishes the decision and returns. This module
  shows that VerifyScript then finds its own frame, the saved stack and the
  witness as it left them.

  Checked claims:
  * Memory outside the interpreter's own ranges is the same as at the call.
  * A script that matches no template meets the verifier's tests.
  * The decision determines the verdict and the status.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open SequencePool (headers payload reader signatureBuffer Earlier)
open StackItems (Items)
open Eval.Payload.Sequence (Position protect)
open Verify
open VerifyWitness (sp low away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable live kept ordered imageIndex)
open KeyHash (StackRoom ScriptImage SignatureStore staticByte staticSpan)
open Flagged (registers resultStack)
open EngineWitness (Segment)

set_option maxRecDepth 65536

variable {m : Memory} {c t w z out : State} {sig pk signature key : List UInt8} {flags : Flags}
  {tokens : List Script.Token} {array fresh p q : Word} {capacity count cap index : Nat}
  {items stack : Items} {ok empty : Bool} {cursor : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A script in the fixture's heap form that is neither P2SH nor a witness
program passes both template tests. -/
theorem noTemplate {script : List UInt8} (h : ScriptImage script m) (small : script.length ≤ 10000)
    (hash : Script.isPayToScriptHash script = false)
    (program : Script.witnessProgram? script = none) :
    Nonmatching permissions m 0x3000 (Slots (templateLow sp) sp (fun _ _ => True)) := by
  have lay := ordered small
  have storage : Core.Storage m 0x3000 0x10000 script.length := by
    refine .inr ⟨?_, ?_⟩
    · rw [Tokenizer.Keeps.read h (staticSpan (by decide))]
      exact Core.SequenceScript.readSizeWith (i := 3) lay rfl (by omega)
    rw [Tokenizer.Keeps.read h (staticSpan (by decide))]
    exact Segment.readFieldWith (i := 1) lay rfl
  have view := Core.SequenceScript.scriptWith (fallback := supplied.bytes) (base := 0x10000)
    (i := imageIndex 0x10000) lay rfl small (by decide)
  have loc : (0x10000 : Word).toNat = 0x10000 := rfl
  have span : Span staticByte 0x10000 script.length := staticSpan (by omega)
  refine .inr ⟨0x10000, _, script, storage, view.after (fun i hi => h _ (span.2 i hi)),
    ⟨by decide, readable (by decide)⟩, readable (by omega),
    ⟨away (by decide), away (by decide), trivial⟩,
    ⟨?_, ?_, trivial⟩, hash, program⟩
  · have base : (templateLow sp).toNat = 0x7cd0 := by decide
    exact away (by omega)
  have base : sp.toNat = 0x7d30 := rfl
  exact away (by omega)

/-- The addresses that the locking interpreter leaves alone. -/
def Untouched (a : Word) (k : Nat) : Prop :=
  a.toNat + k ≤ 0x4000 ∨ 0x4004 ≤ a.toNat ∧ a.toNat + k ≤ 0x7000 ∨
    0x7d30 ≤ a.toNat ∧ a.toNat + k ≤ 0x7d68 ∨ 0x7d80 ≤ a.toNat ∧ a.toNat + k ≤ 0x7ea9 ∨
    0x7eb0 ≤ a.toNat ∧ a.toNat + k ≤ 0x1000000 ∨ 0x4300000 ≤ a.toNat ∧ a.toNat + k ≤ 0x4390000

/-- The interpreter's pushes leave the same addresses alone. -/
theorem AtLock.untouched (h : AtLock flags sig pk tokens array capacity items t)
    {buf : Word} (at' : Position permissions lockLive (0 + coreRV64EvalScriptBase) (child sp)
      0x6028 0xc0ffee (0x10000 + word pk.length) t.regs t.mem stack fresh count buf cap
      cursor c index) {a : Word} {k : Nat} (safe : Untouched a k) :
    readLE c.mem a k = readLE t.mem a k := by
  unfold Untouched at safe
  have span : Span lockLive a k := by
    by_cases below : a.toNat + k ≤ 0x1000000
    · exact (kept (by omega)).mono moreLive
    refine ⟨by omega, fun i hi => .inr ?_⟩
    have base : Flagged.backup.toNat = 0x4300000 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, base]
    change _ < 0x90000
    omega
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := h.call
  have none : t.regs 15 = sp + 344 := data
  have err : t.regs 16 = 0x4000 := status
  have one : (child sp + -112).toNat = 0x75f0 := by decide
  have two : (child sp).toNat = 0x7660 := rfl
  have three : (sp + 344 + 33).toNat = 0x7ea9 := rfl
  have four : (sp + 344 + 36).toNat = 0x7eac := rfl
  have five : (0x4000 : Word).toNat = 0x4000 := rfl
  have six : (sp + 56).toNat = 0x7d68 := rfl
  have same := at'.frame.prior.field span (away (by omega))
    ⟨away (by omega), by rw [none]; exact away (by omega), by rw [none]; exact away (by omega),
      fun _ => by rw [err]; exact away (by omega)⟩
    (by rw [dst]; exact away (by omega)) 0 k (by omega)
  rwa [show a + word 0 = a by simp [word]] at same

/-- The verifier finds its own state after the interpreter's return. -/
theorem AtLock.home (h : AtLock flags sig pk tokens array capacity items t)
    (small : pk.length ≤ 10000) (sized : Sized items) (limit : items.length ≤ 1000)
    {buf : Word} (at' : Position permissions lockLive (0 + coreRV64EvalScriptBase) (child sp)
      0x6028 0xc0ffee (0x10000 + word pk.length) t.regs t.mem stack fresh count buf cap
      cursor c index)
    (view : WitnessView permissions (memory sig pk) 0x4900 empty)
    (carry : ∀ {a k}, Untouched a k → readLE out.mem a k = readLE c.mem a k)
    (back : out.pc = coreRV64VerifyScriptBase + 328)
    (restore : GetOp.Restored t.regs out.regs) (image : ScriptImage pk out.mem) :
    Home flags pk items empty out := by
  have same {a : Word} {k : Nat} (safe : Untouched a k) : readLE out.mem a k = readLE t.mem a k :=
    (carry safe).trans (h.untouched at' safe)
  have link : registers flags 1 &&& ~~~1 = registers flags 1 := by
    change VerifySequenceFixture.regs 1 &&& ~~~1 = VerifySequenceFixture.regs 1
    decide
  obtain ⟨_, cell, _, _, _, guard, _⟩ := at'.frame.check
  have key' : readLE out.mem 0x6028 8 = 0xc0ffee :=
    (carry (.inr (.inl (by decide)))).trans guard
  have cell' : readLE out.mem (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028 :=
    (carry (.inr (.inr (.inr (.inr (.inl (by decide))))))).trans
      (by simpa using cell)
  have outer : Verify.Saved out.mem sp 0xc0ffee (registers flags) := h.saved.after
    fun off lo hi => same (.inr (.inr (.inr (.inr (.inl (by
      have := BitVec.toNat_add sp off
      have : sp.toNat = 0x7d30 := rfl
      omega))))))
  obtain ⟨env, _, _, live'⟩ := KeyHash.verifierFrom (q := registers flags)
    ⟨t, h.call, rfl⟩ ⟨rfl, link⟩ outer key' restore image small
    (image.mapped small (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel))
  refine ⟨back, env, live', ?_, image, cell', ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, s2, _⟩ := restore
    rw [s2, h.witness]
    change selectedWitness coreRV64VerifyScriptBase 0x4900 = _
    rw [selectedWitness, ite_eq_right (by decide)]
  · rw [same (.inr (.inr (.inl (by decide)))), h.bit]
    exact (Flagged.resultMasks flags).2.1
  · refine h.backup.after sized limit (fun i fit => same ?_) fun a k first last =>
      same (.inr (.inr (.inr (.inr (.inr ⟨first, last⟩)))))
    refine .inr (.inr (.inr (.inl ?_)))
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    have : (sp + 80).toNat = 0x7d80 := rfl
    omega
  have keep {a : Word} (safe : Protected live sp low (registers flags 15) a 8)
      (here : Untouched a 8) : readLE out.mem a 8 = readLE (memory sig pk) a 8 :=
    (same here).trans (h.keep a 8 safe)
  have fields : Protected live sp low (registers flags 15) 0x4900 16 :=
    ⟨kept (by decide), away (by decide), away (by decide), away (by decide),
      fun _ => (away (by decide) : DisjointRead 0x4000 4 0x4900 16)⟩
  refine ⟨view.1, view.2.1, ?_⟩
  have second : readLE out.mem (0x4900 + 8) 8 = readLE (memory sig pk) (0x4900 + 8) 8 :=
    keep (fields.field 8 8 (by decide)) (.inr (.inl (by decide)))
  rw [keep (by simpa using fields.field 0 8 (by decide)) (.inr (.inl (by decide))), second]
  exact view.2.2

variable [room : StackRoom (BitVec 64)]

/-- Outside these addresses nothing changes after the dispatch. -/
theorem Reply.untouched (h : Reply pk ok c w)
    (mem : m = storeLE 4 (resultStack ok w.mem) 0x4000 0) {a : Word} {k : Nat}
    (safe : Untouched a k) : readLE m a k = readLE c.mem a k := by
  unfold Untouched at safe
  have one : (child sp + 72).toNat = 0x76a8 := rfl
  have two : (child sp + 120).toNat = 0x76d8 := rfl
  have three : (child sp + 202).toNat = 0x772a := rfl
  have four : (sp + 64).toNat = 0x7d70 := rfl
  have five : (0x7000 : Word).toNat = 0x7000 := rfl
  have six : (payload 2).toNat = 0x4000800 := rfl
  have seven : signatureBuffer.toNat = 0x4600000 := rfl
  have eight : (0x4000 : Word).toNat = 0x4000 := rfl
  rw [mem, DisjointRead.read_store (away (by omega))]
  exact h.kept (away (by omega)) (away (by omega)) (away (by omega)) (away (by omega))
    (away (by omega)) (KeyHash.baseAway (by omega)) (away (by omega)) (away (by omega))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
