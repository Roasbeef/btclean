import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalSingleHashCode

/-!
  # RIPEMD160, SHA1 and SHA256 on RV64

  Checked claims:
  * `singleDigest`: each of the three opcodes leaves its digest of the top
    element in the block of the result.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

/-- One hash class computes the digest. -/
theorem singleDigest {x : HashKind} {c : Hasher} {o : Word} {l : Nat}
    (one : (x, c, o, l) ∈ singles) : DigestRuns x := by
  intro p H lib S base start cell old out b E mine k n room cap last bytes rows row u post code
    fixed h site at_ next
  obtain ⟨slot, width, digest, even, even', even''⟩ : (o, c.size) ∈ hashSlots ∧
      c.width = x.width ∧ c.digest = x.digest ∧ (evalEntry + word l).toNat % 2 = 0 ∧
      (evalEntry + word (l + 16)).toNat % 2 = 0 ∧ (evalEntry + word (l + 24)).toNat % 2 = 0 := by
    simp only [singles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
    rcases one with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨by decide, rfl, rfl, by decide, by decide, by decide⟩
  have linked {k rows b w bytes} {m : Memory}
      (h : Digesting p H S base start E mine k m n old room last out cap rows b w bytes) :=
    fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨u1, path1, call1, hold1, regs1, obj1⟩ := singleStart one (linked h) hold
  refine .code path1 (Digesting.construct code fixed (call1.mem.symm ▸ h) call1 even obj1 slot
    fun v1 at1 h1 init _ => ?_)
  have regs1 := regs1.back at1 (by simp [saved])
  simp only [Regs, List.forall_mem_cons] at regs1
  obtain ⟨ctx, head, -⟩ := regs1
  obtain ⟨header, -, few, source, -, short⟩ := h1.1.top fixed
  obtain ⟨u2, path2, call2, hold2, obj2, src2, count2⟩ := singleWrite one (linked h1)
    (hold1.back at1) ctx (head.trans at_) source (place_even h1.1.even rows) header.first
    header.last
  rw [← at1.pc] at path2
  refine .code path2 (Digesting.writeTop code fixed (call2.mem.symm ▸ h1) call2 even' obj2 slot src2
    count2 (call2.mem.symm ▸ init) fun v2 at2 h2 held r10 => ?_)
  obtain ⟨u3, path3, call3, hold3, obj3, dst3⟩ :=
    singleLast one (linked h2) room' (hold2.back at2) h2.2.1.first
  rw [← at2.pc] at path3
  refine .code path3 (Digesting.finalize code fixed (call3.mem.symm ▸ h2) call3 even''
    (obj3.trans r10) slot dst3 width (call3.mem.symm ▸ held) fun v3 at3 h3 => ?_)
  obtain ⟨u4, path4, site4, mem4⟩ := singleDone one (linked h3) (hold3.back at3)
  rw [← at3.pc] at path4
  exact .code path4 (next u4 site4 (by rw [mem4, ← digest]; exact h3))

end BtcLean.Impl.ISA.RV64.CoreEval
