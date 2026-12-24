import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerCopyCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthTransfer
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadInput

/-!
  # The RV64 checker copies the entire admitted key

  A successful shape test bounds the stack write. The second owned
  item furnishes the readable bytes and separates them from the stack.

  Checked claims:
  * The original key vector supplies a disjoint, readable source.
  * Only a 33-byte or 65-byte key can reach this copy site.
  * The service copies that exact interval at this return address.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open VerifySequencePool (move)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The second owned vector supplies the bytes of the key, disjoint
from the caller's protected ranges. -/
theorem CodeMemory.keyInput (h : CodeMemory hash signature key ptr address array r m)
    (pos : 0 < key.length) (bound : key.length ≤ 520) : PayloadInput m address key := by
  obtain ⟨contents, owned, _⟩ := h.store.contents
  have fresh := owned.tail.head pos
  have fits := fresh.2.2.2.1
  refine ⟨pos, fresh.1.2.1, ⟨?_, by omega, contents.tail.head.2⟩, ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : key.length < 2 ^ 64), Nat.mod_eq_of_lt fits]
  exact fun _ _ span => (fresh.apart (span.mono fun _ hx => .inl hx)).flip

omit supplied in
/-- A matching key size fixes one of the two copy lengths. -/
theorem keyCopyLength (good : Spend.HasKeyShape key) :
    key.length = 33 ∨ key.length = 65 :=
  or_iff_not_imp_left.mpr fun h => by
    by_contra other
    exact Spend.badShape_of_length h other good

omit supplied in
/-- At the key copy site the service writes the requested source
snapshot and returns to the tag load. -/
theorem keyCopyReply (pc : s.pc = 0x5700)
    (link : s.regs 1 = coreRV64CheckECDSASignatureBase + 162)
    (top : s.regs 2 = deleteFrame) (dst : s.regs 10 = checkedKey)
    (arg : s.regs 12 = word n) (len : n = 33 ∨ n = 65) :
    respond s = some (move s) := by
  have count : s.regs 12 = 33 ∨ s.regs 12 = 65 := by
    rw [arg]
    rcases len with rfl | rfl <;> decide
  rw [respond, pc, link, dst, top, ite_eq_right (by decide),
    ite_eq_right (fun h => (by decide : (0x5700 : Word) ≠ VerifyWitness.fill) h.1),
    ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (fun h => (by decide : (0x5700 : Word) ≠ 0x5500) h.1),
    ite_eq_right (fun h => (by decide : coreRV64CheckECDSASignatureBase + 162 ≠
      coreRV64PrevectorChangeBase + 134) h.2.1),
    ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl, rfl, count⟩]

/-- A complete key transfer starts at the linked stub, satisfies all
memory obligations and returns with the exact copied bytes. -/
def KeyTransfer (address : Word) (n : Nat) (s t : State) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ call.pc = 0x5700 ∧
    call.regs 1 = coreRV64CheckECDSASignatureBase + 162 ∧ call.regs 2 = deleteFrame ∧
    deleteFrame.toNat % 16 = 0 ∧ call.regs 10 = checkedKey ∧
    call.regs 11 = address ∧ call.regs 12 = word n ∧ (n = 33 ∨ n = 65) ∧
    Span permissions.readable address n ∧ Span permissions.writable checkedKey n ∧
    DisjointRead checkedKey n address n ∧ respond call = some t ∧ t.regs = call.regs ∧
    Core.Copy.Prefix s.mem t.mem address checkedKey n n

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
