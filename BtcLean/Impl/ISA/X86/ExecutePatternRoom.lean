import BtcLean.Impl.ISA.X86.ExecutePatternHeader

/-!
  # The append capacity check in pushEncoding

  Checked claims:
  * The linked comparison takes the no-growth branch with both
    the total encoded size and the saved capacity unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}

variable {bytes : List UInt8} {width total src : Word}

/-- The complete encoding length is the header width plus the raw payload. -/
theorem patternTotal (limit : bytes.length ≤ 520) :
    word (Spend.signatureHeader bytes).length + word bytes.length =
      word (Script.pushEncoding bytes).length := by
  rw [Spend.signaturePush limit, List.length_append]
  exact (BitVec.ofNat_add _ _).symm

/-- At the common append instruction the sum equals the saved capacity,
so the linked unsigned comparison skips growslice for every header. -/
theorem patternRoom (mapped : Mapped btcdAMD64PushEncodingBase btcdAMD64PushEncoding m)
    (ex : UserSpan p.executable btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size)
    (size : r 1 + r 7 = r 2) :
    CheckedArrives p ⟨btcdAMD64PushEncodingBase + 247, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushEncodingBase + 294 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put r 3 (r 2)) := by
  x86_block mapped
  rw [show r 7 + 0 = r 7 from BitVec.add_zero _, show 0 + (r 1 + r 7) = r 1 + r 7 from
    BitVec.zero_add _, size, ite_eq_left (by simp)]
  exact ⟨(ex.2 294 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
