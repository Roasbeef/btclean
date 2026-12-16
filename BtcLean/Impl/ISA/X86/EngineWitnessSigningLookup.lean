import BtcLean.Impl.ISA.X86.EngineWitnessSigningResetReady
import BtcLean.Impl.ISA.X86.ExecuteSigningAssert

/-!
  # The concrete hash driver's lookup

  Checked claims:
  * The first checked probe uses the installed type hash.
  * The zero cache mask and empty slot force a miss.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The state after the real first lookup, with the observed type
hash and the empty slot next to the actual concrete type address. -/
structure WriterMiss (z a : State) : Prop where
  /-- A checked prefix holds the original cache mask and type hash. -/
  lookup : ∃ t, CheckedTrace (hashAccess permissions) z t ∧
    t.pc = btcdAMD64DoubleHashRawBase + 90 ∧ t.mem = z.mem ∧
    t.regs 1 = btcdAMD64EmptyAssertCache ∧ t.regs 2 = 0 ∧
    t.regs 3 = ((readLE z.mem (btcdAMD64ShaDigestPointerTypeBase + 16) 4).truncate
      32).zeroExtend 64 ∧ CheckedTrace (hashAccess permissions) t a
  /-- The pointer comparison has missed. -/
  pc : a.pc = btcdAMD64DoubleHashRawBase + 117
  /-- The checked lookup does not write memory. -/
  mem : a.mem = z.mem
  /-- The driver still has the same frame and zero vector. -/
  caller : a.regs 4 = driverSP + 8 ∧ a.regs 5 = driverSP + 104 ∧ a.regs 14 = 0x6000 ∧
    a.fsBase = z.fsBase ∧ a.regs 46 = 0 ∧ a.regs 47 = 0
  /-- The observed cache entry is empty. -/
  slot : a.regs 7 = 0
  /-- The compared concrete type is the digest pointer. -/
  typ : a.regs 8 = btcdAMD64ShaDigestPointerTypeBase

/-- The real hash-interface word agrees with the pointer type's
hash. The first slot is empty irrespective of this hash value. -/
theorem ResetReturn.lookup (result : ResetReturn y z) (state : HashState x z) :
    ∃ a, WriterMiss z a := by
  have img := SigningSerial.driver state.linked
  have writer := state.methods.writer
  obtain ⟨mask, zero, _⟩ := state.methods.cache
  obtain ⟨_, t, path, pc, sp, bp, gor, seg, l, h, table, clear, value, mem⟩ :=
    driverCache (r := z.regs) (f := z.flags) (fs := z.fsBase) img.1 img.2.1
      (readable (by decide)) (readable (by decide)) (readable (by decide)) writer.cache mask
  rw [← result.pc] at path
  rw [writer.hash] at value
  obtain ⟨_, a, test, next, stack, frame, thread, fs, low, high, slot, typ, out⟩ :=
    driverProbe (f := t.flags) (fs := t.fsBase) (m := t.mem) (by rw [mem]; exact img.1)
      img.2.1 (readable (by decide)) (by rw [mem]; exact zero) table clear
  rw [← pc] at test
  obtain ⟨top, base, g, _, lo, hi⟩ := result.caller
  exact ⟨a, ⟨t, hashAccess_trace path, pc, mem, table, clear, value, hashAccess_trace test⟩,
    next, out.trans mem, ⟨stack.trans (sp.trans top), frame.trans (bp.trans base),
      thread.trans (gor.trans g), fs.trans seg, low.trans (l.trans lo),
      high.trans (h.trans hi)⟩, slot, typ⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
