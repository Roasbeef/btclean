import BtcLean.Impl.ISA.X86.ExecuteParseError

/-!
  # The linked signature parse result test on x86-64

  Checked claims:
  * The real low-byte test selects the parse error or the saved hash
    method and nil interface. Both branches execute a checked return.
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

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The signature reply reaches the common caller with either the
original hash method or the same parse error as on key failure. -/
theorem parseResult
    (code : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (read : UserSpan p.readable sp 200) (top : r 4 = sp + 56)
    (ret : readLE m (sp + 136#64) 8 = btcdAMD64ParseBaseSigVerifierBase + 118)
    (first : UserSpan p.readable btcdAMD64ErrECDSAParseBase 8)
    (second : UserSpan p.readable (btcdAMD64ErrECDSAParseBase + 8) 8)
    (tag : readLE m btcdAMD64ErrECDSAParseBase 8 = btcdAMD64ErrorStringITabBase)
    (obj : readLE m (btcdAMD64ErrECDSAParseBase + 8) 8 = btcdAMD64ECDSAParseErrorBase)
    (method : UInt8) (saved : (readLE m (sp + 92#64) 4).truncate 32 = method.toBitVec.zeroExtend 32)
    (ok : Bool) (bit : (r 0).truncate 8 = if ok then 1 else 0) :
    RunToRet (some p) ⟨btcdAMD64ParseBaseSigAndPubkeyBase + 358, r, f, m, fs⟩
      (ParseRegisters m sp fs r ok method) := by
  have access : Need (some p) (fun p => UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size) := Need.some.mpr ex
  x86_block code
  rw [bit]
  cases ok
  · rw [ite_eq_left (by decide)]
    exact parseError (.inl rfl) code ex read top ret first second tag obj method
  rw [ite_eq_right (by decide)]
  unfold ParseRegisters
  x86_block code
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd, saved]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), by rw [ret]; decide, ret, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
