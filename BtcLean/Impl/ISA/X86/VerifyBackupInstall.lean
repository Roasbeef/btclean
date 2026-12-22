import BtcLean.Impl.ISA.X86.VerifyBackupHeader

/-!
  # Publishing a variable-size P2SH stack on x86-64

  The verifier installs the saved vector using the spilled size
  and resumes the locking script setup at the common offset.

  Checked claims:
  * The installed saved stack starts at the returned pointer and
    ends at the allocated byte count. No other memory changes.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs dst err : Word}

private theorem published (m : Memory) (sp dst bytes : Word) :
    let out := storeLE 8 (storeLE 8 (storeLE 8 m (sp + 2016#64) dst)
      (sp + 2032#64) (dst + bytes)) (sp + 2024#64) (dst + bytes)
    Output.Header out (sp + 2016) dst (dst + bytes) (dst + bytes) ∧
      Framed m out (sp + 2016) 24 := by
  dsimp only
  constructor
  · simp (disch := decide) only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd,
      DisjointRead.read_field, Scan.read_eight, and_true]
    exact Scan.read_eight ..
  · have first : sp + 2016#64 = sp + 2016 + 0#64 := (BitVec.add_zero _).symm
    have second : sp + 2032#64 = sp + 2016 + 16#64 := by rw [BitVec.add_assoc]; rfl
    have third : sp + 2024#64 = sp + 2016 + 8#64 := by rw [BitVec.add_assoc]; rfl
    rw [second, third, first]
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl

set_option maxHeartbeats 420000 in
-- Check the three stores and the join through the large verifier prefix.
/-- After the final item the linked verifier publishes the saved
vector and resumes at the locking script setup with the caller's
stack pointer, frame base and status pointer intact. -/
theorem backupInstall {bytes : Word} (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (live : Live sp err r) (vec : r 14 = dst)
    (size : readLE m (sp + 1912#64) 8 = bytes)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1637, r, f, m, fs⟩ (fun t =>
      t.pc = base + 408 ∧ t.fsBase = fs ∧ Live sp err t.regs ∧
      Output.Header t.mem (sp + 2016) dst (dst + bytes) (dst + bytes) ∧
      Framed m t.mem (sp + 2016) 24) := by
  have bp := live.2.1
  have head := Spend.xSlot (off := 2016#64) (n := 8) write (by decide)
  have tail := Spend.xSlot (off := 2032#64) (n := 8) write (by decide)
  have mid := Spend.xSlot (off := 2024#64) (n := 8) write (by decide)
  x86_block mapped
  x86_frame bp
  refine ⟨Spend.xSlot access (by decide), head, ?_⟩
  rw [size, vec]
  have a := Eval.mapStore (v := dst) mapped ex head
  x86_block a
  x86_frame bp
  rw [vec]
  refine ⟨tail, ?_⟩
  have b := Eval.mapStore (v := dst + bytes) a ex tail
  x86_block b
  x86_frame bp
  refine ⟨mid, ?_⟩
  have c := Eval.mapStore (v := dst + bytes) b ex mid
  x86_block c
  exact ⟨(ex.2 408 (by decide +kernel)).1, _, .refl, rfl, rfl, ⟨live.1, bp, live.2.2⟩,
    published m sp dst bytes⟩

end BtcLean.Impl.ISA.X86.Verify
