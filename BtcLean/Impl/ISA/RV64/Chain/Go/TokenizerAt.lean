import BtcLean.Impl.Btcd.RiscV.Heap
import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # A script tokenizer in btcd's memory

  The structure txscript.ScriptTokenizer has 88 bytes: the slice of the script, the version,
  the offset of the next opcode, the number of the last opcode, a pointer to the record of
  the last opcode, the slice of its data and the error.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The tokenizer at `t` has a script of `n` bytes at `d`. The next opcode is at `off`, and
there was no error. -/
structure TokenizerAt (m : Memory) (t d : Word) (cap n off : Nat) : Prop where
  /-- The script. -/
  ptr : readLE m t 8 = d
  /-- Its length. -/
  len : readLE m (t + 8#64) 8 = BitVec.ofNat 64 n
  /-- The capacity of the slice. -/
  space : readLE m (t + 16#64) 8 = BitVec.ofNat 64 cap
  /-- The offset. -/
  off : readLE m (t + 28#64) 4 = BitVec.ofNat 64 off
  /-- The error is nil. -/
  err : readLE m (t + 72#64) 8 = 0#64

end BtcLean.Impl.ISA.RV64.Go
