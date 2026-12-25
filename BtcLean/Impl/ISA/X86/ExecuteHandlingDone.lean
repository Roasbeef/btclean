import BtcLean.Impl.ISA.X86.ExecuteHandlerKept
import BtcLean.Impl.ISA.X86.ExecuteHandlingEntry
import BtcLean.Impl.ISA.X86.ExecuteOverCount
import BtcLean.Impl.ISA.X86.ExecuteResumed

/-!
  # Step goes on after the routine of an opcode on x86-64

  Checked claims:
  * After a nil return of the routine, Step is at its test of the outcome.
  * After an error return, Execute returns the same error to its caller.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (EngineKept)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap before : Memory}
  {old fs vm pair main bp ra g data index capacity ordinal dest link : Word}
  {bytes : List UInt8} {pos cap d e count : Nat} {byte : UInt8} {t v : State}

/-- A field of the callers' frames in the notation of the blocks. -/
theorem HandlerKept.frame (h : HandlerKept live old vm m heap) (off : Word) (n : Nat)
    (low : 32 ≤ off.toNat) (fits : off.toNat + n ≤ 440) :
    readLE heap (child old + off) n = readLE m (child old + off) n := by
  simpa [word] using h.frames off.toNat n low fits

/-- A field of the engine in the notation of the blocks. -/
theorem HandlerKept.field (h : HandlerKept live old vm m heap) (off : Word) (n : Nat)
    (fits : off.toNat + n ≤ 440) (gap : off.toNat + n ≤ 296 ∨ 304 ≤ off.toNat) :
    readLE heap (vm + off) n = readLE m (vm + off) n := by
  simpa [word] using h.engine off.toNat n fits gap

/-- After a nil return, Step tests the outcome of the opcode. -/
theorem Handling.done (env : LoopEnv p live m old g vm pair main)
    (at_ : Handling live m old fs vm main bp ra g data index bytes pos capacity.toNat d count
      ordinal dest link before v)
    (ctx : ParseInput p live m old g data capacity bytes) (call : DirectCall byte dest link)
    (kept : HandlerKept live old vm v.mem t.mem)
    (back : t.pc = link ∧ t.regs 4 = child old - 64 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0) (nil : t.regs 0 = 0)
    (header : SliceAt t.mem (vm + 288) main (word e) (word 1003)) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧
      Stepped live m old fs vm main bp ra g data index bytes (pos + 1) capacity.toNat e ordinal
        (word (count + 1)) u) := by
  obtain ⟨pc', r, f, out, tls⟩ := t
  dsimp only at back nil header kept ⊢
  obtain ⟨rfl, top, thread, rfl, lo, hi⟩ := back
  have all := at_.kept.trans kept.live
  have read := region ctx.access.layout.read env.setup.read
  have dispatch := env.code.dispatch.after all
  have execute := env.code.execute.after all
  obtain ⟨l1, l2, l3, l4⟩ := at_.links
  rw [← kept.frame _ _ (by decide) (by decide)] at l1 l2 l3 l4
  obtain ⟨before1, ⟨_, r1, f1, m1, fs1⟩, path1, -, last1, pc1, sp1, -, g1, tls1, lo1, hi1, mem1,
    tag1, -⟩ := call.leave (f := f) (fs := tls) dispatch.1 dispatch.2.1 read
      (top.trans (BitVec.sub_eq_add_neg _ _)) l1 l2
  dsimp only at pc1 sp1 g1 tls1 lo1 hi1 mem1 tag1
  subst pc1 mem1 tls1
  obtain ⟨before2, w, path2, -, last2, pc2, sp2, -, g2, tls2, lo2, hi2, mem2, tag2, -⟩ :=
    leaveOpcode (f := f1) (fs := fs1) execute.1 execute.2.1 read sp1 l3 l4
  refine ⟨call.canonical, w,
    (path1.tail last1).trans (path2.tail last2), mem2, ?_⟩
  rw [← mem2] at header kept all
  exact {
    entry := ⟨pc2, sp2, g2.trans (g1.trans thread), tls2, lo2.trans (lo1.trans lo),
      hi2.trans (hi1.trans hi), tag2.trans (tag1.trans nil)⟩
    saved := by
      simpa (disch := decide) only [SavedCalls, kept.frame] using at_.saved
    receiver := (kept.frame 360 8 (by decide) (by decide)).trans at_.receiver
    kept := all
    context := by simpa (disch := decide) only [PushContext, kept.field] using at_.context
    header := header
    input := env.input ctx at_.input all fun off n lo hi => kept.field off n (by omega) (by omega)
    err := (kept.field 256 8 (by decide) (by decide)).trans at_.err
    position := (kept.field 160 8 (by decide) (by decide)).trans at_.position
    current := (congrArg (BitVec.truncate 32) (kept.field 208 4 (by decide) (by decide))).trans
      at_.current
    charged := (kept.field 376 8 (by decide) (by decide)).trans at_.charged }

/-- After an error return, Execute returns the same error. -/
theorem Handling.failed (env : LoopEnv p live m old g vm pair main)
    (at_ : Handling live m old fs vm main bp ra g data index bytes pos cap d count
      ordinal dest link before v)
    (ctx : ParseInput p live m old g data capacity bytes) (call : DirectCall byte dest link)
    (kept : HandlerKept live old vm v.mem t.mem)
    (back : t.pc = link ∧ t.regs 4 = child old - 64 ∧ t.regs 14 = g ∧ t.fsBase = fs)
    (tag : t.regs 0 = btcdAMD64ErrorITabBase) (canonical : ra.toNat < 2 ^ 47) :
    CheckedArrives p t (fun u => u.pc = ra ∧ u.regs 4 = child old + 440 ∧ u.regs 5 = bp ∧
      u.regs 14 = g ∧ u.fsBase = fs ∧ u.regs 0 = btcdAMD64ErrorITabBase ∧
      u.regs 3 = t.regs 3 ∧ u.mem = t.mem) := by
  obtain ⟨pc', r, f, out, tls⟩ := t
  dsimp only at back tag kept ⊢
  obtain ⟨rfl, top, thread, rfl⟩ := back
  have all := at_.kept.trans kept.live
  have read := region ctx.access.layout.read env.setup.read
  have dispatch := env.code.dispatch.after all
  have execute := env.code.execute.after all
  have method := env.images.method.after all
  have loop := env.images.loop.after all
  have wrapper := env.images.wrapper.after all
  obtain ⟨l1, l2, l3, l4⟩ := at_.links
  rw [← kept.frame _ _ (by decide) (by decide)] at l1 l2 l3 l4
  have saved : SavedCalls out (child old) vm bp ra := by
    simpa (disch := decide) only [SavedCalls, kept.frame] using at_.saved
  obtain ⟨c1, c2, c3, c4, -, c6, c7, -⟩ := saved
  obtain ⟨before1, ⟨_, r1, f1, m1, fs1⟩, path1, -, last1, pc1, sp1, -, g1, tls1, -, -, mem1,
    tag1, val1⟩ := call.leave (f := f) (fs := tls) dispatch.1 dispatch.2.1 read
      (top.trans (BitVec.sub_eq_add_neg _ _)) l1 l2
  dsimp only at pc1 sp1 g1 tls1 mem1 tag1 val1
  subst pc1 mem1 tls1
  obtain ⟨before2, ⟨_, r2, f2, m2, fs2⟩, path2, -, last2, pc2, sp2, -, g2, tls2, -, -, mem2, tag2,
    val2⟩ := leaveOpcode (f := f1) (fs := fs1) execute.1 execute.2.1 read sp1 l3 l4
  dsimp only at pc2 sp2 g2 tls2 mem2 tag2 val2
  subst pc2 mem2 tls2
  obtain ⟨before3, ⟨_, r3, f3, m3, fs3⟩, path3, -, last3, pc3, sp3, -, g3, tls3, -, -, mem3, tag3,
    val3⟩ := leaveFailedStep (f := f2) (fs := fs2) method.1 method.2.1 read
      (tag2.trans (tag1.trans tag)) sp2 c7 c6
  dsimp only at pc3 sp3 g3 tls3 mem3 tag3 val3
  subst pc3 mem3 tls3
  have now := tag3.trans (tag2.trans (tag1.trans tag))
  obtain ⟨before4, ⟨_, r4, f4, m4, fs4⟩, path4, -, last4, pc4, sp4, -, g4, tls4, -, -, mem4, tag4,
    val4⟩ := leaveFailedLoop (f := f3) (fs := fs3) loop.1 loop.2.1 read now sp3 c4 c3
  dsimp only at pc4 sp4 g4 tls4 mem4 tag4 val4
  subst pc4 mem4 tls4
  obtain ⟨before5, u, path5, -, last5, pc5, sp5, bp5, g5, tls5, -, -, mem5, tag5, val5⟩ :=
    leaveWrapper (f := f4) (fs := fs4) wrapper.1 wrapper.2.1 read sp4 c2 c1 canonical
  exact ⟨call.canonical, u, (path1.tail last1).trans ((path2.tail last2).trans
    ((path3.tail last3).trans ((path4.tail last4).trans (path5.tail last5)))), pc5, sp5, bp5,
    g5.trans (g4.trans (g3.trans (g2.trans (g1.trans thread)))), tls5,
    tag5.trans (tag4.trans now), val5.trans (val4.trans (val3.trans (val2.trans val1))), mem5⟩

end BtcLean.Impl.ISA.X86.Execute
