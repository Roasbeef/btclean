import BtcLean.Impl.ISA.RV64.VerifyCopyMove
import BtcLean.Impl.ISA.RV64.VerifyCopyElement

/-!
  # The two RV64 backup paths through the cursor update

  A one-byte push reaches the update directly. On the bulk path
  the trace includes the resolved memmove call and its response.

  Checked claims:
  * The same continuation publishes each copied element.
  * A longer element requires exactly one bulk transfer on this path.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base bias sp guard buf dst fn : Word} {n : Nat} {s t u : State}
  {response : State → Option State}

open BtcLean.Impl.ISA.SpendImages

/-- The inline case takes only checked steps. The bulk case reaches
the resolved library before taking the remaining checked steps. -/
def ViaElement (p : Permissions) (response : State → Option State)
    (base fn sp buf dst : Word) (n : Nat) (s t : State) : Prop :=
  if n = 1 then CheckedTrace p s t
  else ∃ back, Memmove.Via p (copyKeep dst n) response fn (base + 818) sp buf dst n s back ∧
    CheckedTrace p back t

private theorem textGap (space : Span p.writable dst n)
    (ex : TextAccess p base verdictCode.size) :
    DisjointRead dst n base verdictCode.size := by
  intro i hi
  by_contra! hit
  have write := space.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm dst, BitVec.sub_add_cancel] at write
  exact p.protectedCode _ (ex.2.2 i hi) write

/-- For any nonempty item through 520 bytes the linked transfer
fills the new slot, advances both cursors and tests the source end.
Only the bulk path requires a resolved runtime call. -/
theorem transferCopy (path : CheckedTrace p s t)
    (site : CopyDispatch r regs (bias + coreRV64VerifyScriptBase) sp guard buf n m t)
    (mapped : Text.Mapped (bias + coreRV64VerifyScriptBase) verdictCode t.mem)
    (safe : DisjointRead (regs 21) 24 (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (write : Span p.writable (regs 21) 24) (aligned : (regs 21).toNat % 8 = 0)
    (target : DisjointRead (regs 10) n (regs 21) 24)
    (top : sp.toNat % 16 = 0) (pos : 0 < n) (bound : n ≤ 520)
    (read : Span p.readable buf n) (space : Span p.writable (regs 10) n)
    (apart : DisjointRead (regs 10) n buf n)
    (ex : TextAccess p (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (library : 1 < n → Memmove.Resolved p bias fn t.mem ∧
      Memmove.Runtime p (copyKeep (regs 10) n) fn response) :
    ∃ u, ViaElement p response (bias + coreRV64VerifyScriptBase) fn sp buf (regs 10) n s u ∧
      CopiedElement r regs (bias + coreRV64VerifyScriptBase) sp guard buf n m u := by
  obtain ⟨held, choice⟩ := site
  unfold ViaElement
  by_cases one : n = 1
  · simp only [ite_eq_left one] at choice ⊢
    obtain ⟨pc, ptr, copied⟩ := choice
    obtain ⟨u, steps, done⟩ :=
      finishCopyElement mapped safe write aligned target held pc ptr copied ex
    exact ⟨u, path.trans steps, done⟩
  simp only [ite_eq_right one] at choice ⊢
  have many : 1 < n := by omega
  obtain ⟨pc, link, ptr, src, len, mem⟩ := choice
  obtain ⟨loaded, runtime⟩ := library many
  obtain ⟨back, via, ret, dst, copied⟩ :=
    moveCopy loaded runtime pc link ex.1 held.1.1 top ptr src len many bound read space apart
  have intact := copied.1.mapped (textGap space ex) mapped
  obtain ⟨next, resume, atUpdate, same, valPtr, kept⟩ :=
    resumeCopy intact (held.after ret) (ret.1.trans link) rfl dst ex
  have code := resume.mapped intact ex.2
  rw [mem, ← same] at copied
  obtain ⟨u, tail, done⟩ :=
    finishCopyElement code safe write aligned target kept atUpdate valPtr copied ex
  exact ⟨u, ⟨back, via.prepend path, resume.trans tail⟩, done⟩

end BtcLean.Impl.ISA.RV64.Verify
