import BtcLean.Impl.ISA.X86.VerifyCopyNumber
import BtcLean.Impl.ISA.X86.VerifyPushEntry

/-!
  # The x86-64 verifier skips the backup with P2SH disabled

  The successful unlocking call may have left a nonempty vector.
  The linked zero-bit branch reaches the second call setup without
  inspecting either vector.

  Checked claims:
  * A clear low flag bit takes the verifier from +324 to +408.
  * The verifier stores zero in its saved P2SH slot and preserves
    all reads above the low 1,920 bytes of the frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

open BtcLean.Impl.Btcd.RiscV (readLE_store32)

/-- With P2SH disabled a successful first return leads directly to
the second call setup, regardless of the occupied stack depth. -/
theorem skipBackupBit (mapped : Mapped base part m)
    (safe : DisjointRead sp 1920 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624) (yes : r 0 = 1)
    (off : (readLE m (sp + 1960#64) 4).truncate 32 &&& 1 = 0)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 324, r, f, m, fs⟩ (fun t =>
      t.pc = base + 408 ∧ t.fsBase = fs ∧ Live sp (r 15) t.regs ∧
      Framed m t.mem sp 1920 ∧ (readLE t.mem (sp + 1896#64) 4).truncate 32 = 0) := by
  have initial : Framed m m sp 1920 := fun _ _ _ => rfl
  x86_block mapped
  x86_frame top
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  x86_frame bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  have low (v : BitVec 32) :
      (((v.zeroExtend 64 &&& 1).truncate 32).zeroExtend 64) = (v &&& 1).zeroExtend 64 := by
    unfold BitVec.truncate BitVec.zeroExtend
    rw [BitVec.setWidth_and, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    rfl
  rw [low, off]
  x86_save mapped safe top write
  rw [low, off]
  rename_i _ kept
  refine ⟨(ex.2 408 (by decide +kernel)).1, _, .refl, rfl, rfl, ⟨rfl, bp, rfl⟩, kept, ?_⟩
  dsimp only
  rw [readLE_store32]
  rfl

/-- With all flags clear a successful first return leads directly to
the second call setup, regardless of the occupied stack depth. -/
theorem skipBackup (mapped : Mapped base part m)
    (safe : DisjointRead sp 1920 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624) (yes : r 0 = 1)
    (off : (readLE m (sp + 1960#64) 4).truncate 32 = 0)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 324, r, f, m, fs⟩ (fun t =>
      t.pc = base + 408 ∧ t.fsBase = fs ∧ Live sp (r 15) t.regs ∧
      Framed m t.mem sp 1920 ∧ (readLE t.mem (sp + 1896#64) 4).truncate 32 = 0) :=
  skipBackupBit mapped safe access write top bp yes (by rw [off]; rfl) ex

end BtcLean.Impl.ISA.X86.Verify
