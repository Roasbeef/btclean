import BtcLean.Impl.ISA.X86.InterpreterDigest
import BtcLean.Impl.ISA.X86.InterpreterDigestCode

/-!
  # The digests of HASH160 on x86-64

  Both contexts and the inner digest are slots of the frame.

  Checked claims:
  * `hash160Digest`: the block of the result ends up with the HASH160 of the
    top element.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- SHA-256 and RIPEMD-160 run one after the other. -/
theorem hash160Digest : HashKind.hash160.Runs := by
  intro p H lib S base start fs old out b E mine k n room cap last bytes rows row u post code
    fixed h site at_ next
  have linked {k rows b w bytes} {v : State}
      (h : Digesting p H S base start E mine k v.mem n old room last out cap rows b w bytes) :=
    fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨-, u1, path1, heap, clear, call1, obj1⟩ :=
    site.arrives (digestStart (linked h) room' site.top site.frame site.direction)
  refine .code path1 ((h.keep fixed clear (by decide)).construct code fixed call1
    (path1.direction.trans site.direction) (by decide) obj1 (by decide)
    fun v1 at1 h1 init _ => ?_)
  have site1 := EvalSite.back at1 (by simpa [put_apply] using site.frame)
    (by simpa [put_apply] using site.script)
  have ctx : v1.regs 3 = E.sp + 1488#64 := by
    simpa [put_apply] using at1.kept 3 (by simp [calleeSaved])
  have head : v1.regs 13 = nextPlace out rows := by
    simpa [put_apply, at_] using at1.kept 13 (by simp [calleeSaved])
  obtain ⟨header, -, few, source, -, short⟩ := h1.1.top fixed
  obtain ⟨-, u2, path2, call2, obj2, src2, count2⟩ := site1.arrives
    (digestWrite (linked h1) room' site1.top head source header.first header.last)
  have access := h1.1.topSpan fixed
  refine .code path2 (h1.write code fixed call2 (path2.direction.trans site1.direction) (by decide)
    (obj2.trans ctx) (by decide) src2 count2 (by omega) access.1
    (access.2.mono (fixed.frame.slot _ 4104 (by decide))).reads
    (access.2.mono (fixed.frame.slot 1488#64 104 (by decide))).reads init header.data
    fun v2 at2 h2 held _ => ?_)
  have site2 := EvalSite.back at2 site1.frame site1.script
  have end2 := h2.2.1.last
  rw [h2.2.2, BitVec.add_assoc] at end2
  obtain ⟨-, u3, path3, call3, obj3, dst3⟩ := site2.arrives
    (digestFinalize (linked h2) room' site2.top site2.frame h2.2.1.first end2)
  refine .code path3 (h2.finalizeSlot code fixed call3 (path3.direction.trans site2.direction)
    (by decide) (obj3.trans ((at2.kept 3 (by simp [calleeSaved])).trans ctx)) (by decide) dst3
    (by decide) (by decide) held fun v3 at3 h3 inner => ?_)
  have site3 := EvalSite.back at3 (by simpa [put_apply] using site2.frame)
    (by simpa [put_apply] using site2.script)
  have dst : v3.regs 13 = b := by simpa [put_apply] using at3.kept 13 (by simp [calleeSaved])
  have src : v3.regs 14 = E.sp + 1712#64 := by
    simpa [put_apply] using at3.kept 14 (by simp [calleeSaved])
  obtain ⟨-, u4, path4, call4, obj4⟩ :=
    site3.arrives (digestRipemd (linked h3) room' site3.top site3.frame)
  refine .code path4 (h3.construct code fixed call4 (path4.direction.trans site3.direction)
    (by decide) obj4 (by decide) fun v4 at4 h4 init keep4 => ?_)
  have site4 := EvalSite.back at4 (by simpa [put_apply] using site3.frame)
    (by simpa [put_apply] using site3.script)
  have buffer : Clear (spots E.sp [(18446744073709551608#64, 8), (18446744073709547512#64, 4096),
      (1280#64, (Hasher.short .ripemd160).size)]) (E.sp + 1712#64) 32 :=
    Clear.apart (r := (E.sp + 1712#64, 32)) fun q mem =>
      spots_apart (zs := [(1712#64, 32)]) (by decide) q mem _ (List.mem_singleton_self _)
  obtain ⟨-, u5, path5, call5, obj5, src5, count5⟩ :=
    site4.arrives (digestFeed (linked h4) room' site4.top)
  have ctx4 : v4.regs 3 = E.sp + 1280#64 := by
    simpa [put_apply] using at4.kept 3 (by simp [calleeSaved])
  have src4 : v4.regs 14 = E.sp + 1712#64 := by
    simpa [put_apply, src] using at4.kept 14 (by simp [calleeSaved])
  have dst4 : v4.regs 13 = b := by
    simpa [put_apply, dst] using at4.kept 13 (by simp [calleeSaved])
  refine .code path5 (h4.write code fixed call5 (path5.direction.trans site4.direction) (by decide)
    (obj5.trans ctx4) (by decide) (src5.trans src4) count5 (by decide)
    (room'.load _ _ (by decide))
    (SlotsApart.spots (r := (18446744073709547512#64, 4104)) (s := (1712#64, 32))
      (by decide)).reads
    (SlotsApart.spots (r := (1280#64, 96)) (s := (1712#64, 32)) (by decide)).reads init
    ((keep4.argument buffer).trans inner) fun v5 at5 h5 held r0 => ?_)
  have site5 := EvalSite.back at5 site4.frame site4.script
  obtain ⟨-, u6, path6, call6, obj6, dst6⟩ :=
    site5.arrives (digestLast (linked h5) room' site5.top)
  refine .code path6 (h5.finalize code fixed call6 (path6.direction.trans site5.direction)
    (by decide) (obj6.trans r0) (by decide)
    (dst6.trans ((at5.kept 13 (by simp [calleeSaved])).trans dst4)) rfl held
    fun v6 at6 h6 => ?_)
  have site6 := EvalSite.back at6 site5.frame site5.script
  obtain ⟨-, u7, path7, pc7, tls7, regs7, mem7⟩ := site6.arrives (digestDone (linked h6))
  exact .code path7 (next u7 ⟨pc7, regs7 ▸ site6.top, regs7 ▸ site6.frame, regs7 ▸ site6.script,
    tls7, path7.direction.trans site6.direction⟩ (by rw [mem7]; exact h6))

end BtcLean.Impl.ISA.X86.Interpreter
