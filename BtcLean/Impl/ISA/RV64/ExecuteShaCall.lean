import BtcLean.Impl.ISA.RV64.ExecuteShaClear

/-!
  # From RV64 Hash160 to crypto/sha256.Sum256

  The selected Go call first reaches a short trampoline.
  Both the direct call and the jump use the linked images.

  Checked claims:
  * The trampoline preserves the link to Hash160 +128.
  * The SHA-256 primitive receives the three original key slice words.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- All writes in the prologue of scriptcrypto.Hash160 precede its SHA call. -/
def shaStores (m : Memory) (sp link ptr : Word) : Memory :=
  shaClearBytes (shaSpills m sp link ptr) (sp + 144) 20

/-- The linked call and its trampoline jump to SHA-256 without touching the slice. -/
theorem shaJump (text : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (stub : Mapped btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline m)
    (access : TextAccess p btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline.size) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 124, r, m⟩ (fun t =>
      t.pc = btcdRV64Sha256Base ∧ t.regs 1 = btcdRV64Hash160Base + 128 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 12 ∧ t.mem = m) := by
  rv_block text
  change CheckedArrives p ⟨btcdRV64Sha256TrampolineBase, _, _⟩ _
  rv_block stub
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The checked guard, spills, byte clears and call enter crypto/sha256.Sum256
with the original input and the 120-byte Hash160 frame. -/
theorem invokeSha (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (safe : DisjointRead sp 296 btcdRV64Hash160Base btcdRV64Hash160.size)
    (stub : Mapped btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline m)
    (access : TextAccess p btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 136) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 136).toNat) :
    CheckedArrives p ⟨btcdRV64Hash160Base, r, m⟩ (fun t =>
      t.pc = btcdRV64Sha256Base ∧ t.regs 1 = btcdRV64Hash160Base + 128 ∧
      t.regs 2 = sp + 16 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 12 ∧ t.mem = shaStores m sp (r 1) (r 10)) := by
  obtain ⟨⟨a, u, v⟩, start, pc, top, tls, area, ptr, len, cap, spills⟩ :=
    shaEnter mapped ex safe write aligned stack guard room
  dsimp only at pc top tls area ptr len cap spills
  subst a
  have image : Mapped btcdRV64Hash160Base btcdRV64Hash160 v :=
    CheckedTrace.mapped start mapped ex.2
  obtain ⟨⟨b, x, y⟩, clear, ready, regs, zero⟩ :=
    shaClear image ex safe write aligned area
  dsimp only at ready regs zero
  subst b x
  have path := start.trans clear
  obtain ⟨t, jump, dest, link, sp', g, data, size, capacity, out⟩ :=
    shaJump (r := u) (CheckedTrace.mapped path mapped ex.2) ex
      (CheckedTrace.mapped path stub access.2) access
  refine ⟨t, path.trans jump, dest, link, sp'.trans top, g.trans tls,
    data.trans ptr, size.trans len, capacity.trans cap, ?_⟩
  rw [out, zero, spills, shaStores]

end BtcLean.Impl.ISA.RV64.Execute
