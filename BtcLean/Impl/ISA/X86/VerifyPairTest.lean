import BtcLean.Impl.ISA.X86.VerifyPairPushed

/-!
  # The x86-64 verifier reads the second payload

  The caller reads the vector immediately before the end iterator.
  Its payload contains exactly the bytes of the second push.

  Checked claims:
  * The checked byte scan chooses the branch given by castToBool.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Effects)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
  {token : Script.Token} {tail : List UInt8} {ptr move a base : Word} {bytes : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

variable {err dest array address cursor : Word} {payload rest : List UInt8}
  {item : Script.Token} {next : UInt8}

/-- The verifier scans the top item in the two-element array and
branches according to the second payload, including negative zero. -/
theorem PairPushed.test
    (h : PairPushed p live response bias move sp low fs (r 9)
      ptr dest array address bytes payload s t)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s)
    (bound : payload.length ≤ 520)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (mapped : Mapped (bias + coreAMD64VerifyScriptBase) truthCode t.mem)
    (ex : UserSpan p.executable (bias + coreAMD64VerifyScriptBase) truthCode.size) :
    CheckedArrives p t (TopChoice (bias + coreAMD64VerifyScriptBase) sp fs (r 9) array
      (array + 48) t.mem (Script.castToBool payload)) := by
  obtain ⟨pc, regs, flags, heap, seg⟩ := t
  obtain ⟨_, _, top, bp, status, dst, _⟩ := call
  obtain ⟨_, ⟨_, _, _, slots, storage⟩, ret, thread, ⟨rsp, _, rbp, _, _, _, errReg⟩,
    ok, header, _, ⟨⟨start, stop, _⟩, contents⟩, _⟩ := h
  dsimp only at ret thread rsp rbp errReg ok header start stop contents mapped ⊢
  subst pc seg
  rw [dst] at header
  rw [top, BitVec.add_assoc] at rsp
  have fit := storage.2.2.2.1
  have view : ScriptRange heap address (address + word payload.length) payload := by
    refine ⟨?_, by omega, contents⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show payload.length < 2 ^ 64 by omega), Nat.mod_eq_of_lt fit]
  have last := header.2.1
  rw [BitVec.add_assoc] at last
  have pos : array + 48 + -24 = array + 24 := by rw [BitVec.add_assoc]; rfl
  have next : array + 48 + -16 = array + 24 + 8 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have element : UserSpan p.readable (array + 24) 24 := slots.1.2.1.field 24 24 (by decide)
  refine topItem mapped read write rsp (rbp.trans bp) (errReg.trans status) ok
    header.1 last (by simp) ?_ ?_ (by rw [pos]; exact start) (by rw [next]; exact stop)
    view storage.1.2.1 ex
  · rw [pos]
    simpa using element.field 0 8 (by decide)
  · rw [next]
    exact Spend.xSlot element (by decide)

end BtcLean.Impl.ISA.X86.Verify
