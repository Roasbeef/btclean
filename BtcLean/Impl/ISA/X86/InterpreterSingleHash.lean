import BtcLean.Impl.ISA.X86.InterpreterDigest
import BtcLean.Impl.ISA.X86.InterpreterSingleHashCode

/-!
  # RIPEMD160, SHA1 and SHA256 on x86-64

  Checked claims:
  * `singleDigest`: each of the three opcodes leaves its digest of the top
    element in the block of the result.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- One hash class computes the digest. -/
theorem singleDigest {x : HashKind} {c : Hasher} {o : Word} (one : (x, c, o) ∈ singles) :
    x.Runs := by
  intro p H lib S base start fs old out b E mine k n room cap last bytes rows row u post code
    fixed h site at_ next
  obtain ⟨slot, width, digest, user, user', user''⟩ : (o, c.size) ∈ hashSlots ∧
      c.width = x.width ∧ c.digest = x.digest ∧
      (evalEntry + word (x.place + 15)).toNat < 2 ^ 47 ∧
      (evalEntry + word (x.place + 34)).toNat < 2 ^ 47 ∧
      (evalEntry + word (x.place + 49)).toNat < 2 ^ 47 := by
    simp only [singles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
    rcases one with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact ⟨by decide, rfl, rfl, by decide, by decide, by decide⟩
  have fit := (hashSlots_place _ slot).1
  have linked {k rows b w bytes} {v : State}
      (h : Digesting p H S base start E mine k v.mem n old room last out cap rows b w bytes) :=
    fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨-, u1, path1, call1, obj1⟩ :=
    site.arrives (singleStart one (linked h) room' site.top site.frame)
  refine .code path1 (h.construct code fixed call1 (path1.direction.trans site.direction) user obj1
    slot fun v1 at1 h1 init _ => ?_)
  have site1 := EvalSite.back at1 (by simpa [put_apply] using site.frame)
    (by simpa [put_apply] using site.script)
  have ctx : v1.regs 3 = E.sp + o := by
    simpa [put_apply] using at1.kept 3 (by simp [calleeSaved])
  have head : v1.regs 13 = nextPlace out rows := by
    simpa [put_apply, at_] using at1.kept 13 (by simp [calleeSaved])
  obtain ⟨header, -, few, source, -, short⟩ := h1.1.top fixed
  obtain ⟨-, u2, path2, call2, obj2, src2, count2⟩ := site1.arrives
    (singleWrite one (linked h1) room' site1.top head source header.first header.last)
  have access := h1.1.topSpan fixed
  refine .code path2 (h1.write code fixed call2 (path2.direction.trans site1.direction) user'
    (obj2.trans ctx) slot src2 count2 (by omega) access.1
    (access.2.mono (fixed.frame.slot _ 4104 (by decide))).reads
    (access.2.mono (fixed.frame.slot o c.size fit)).reads init header.data
    fun v2 at2 h2 held r0 => ?_)
  have site2 := EvalSite.back at2 site1.frame site1.script
  obtain ⟨-, u3, path3, call3, obj3, dst3⟩ := site2.arrives
    (singleLast one (linked h2) room' site2.top site2.frame h2.2.1.first)
  refine .code path3 (h2.finalize code fixed call3 (path3.direction.trans site2.direction) user''
    (obj3.trans r0) slot dst3 width held fun v3 at3 h3 => ?_)
  have site3 := EvalSite.back at3 site2.frame site2.script
  obtain ⟨-, u4, path4, pc4, tls4, regs4, mem4⟩ := site3.arrives (singleDone one (linked h3))
  exact .code path4 (next u4 ⟨pc4, regs4 ▸ site3.top, regs4 ▸ site3.frame, regs4 ▸ site3.script,
    tls4, path4.direction.trans site3.direction⟩ (by rw [mem4, ← digest]; exact h3))

end BtcLean.Impl.ISA.X86.Interpreter
