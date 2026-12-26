import BtcLean.Impl.ISA.X86.ExecuteSwitchReady
import BtcLean.Impl.ISA.X86.PayToHashBridge

/-!
  # The loop starts the next script on x86-64

  Checked claims:
  * After the end of a script Step returns to the loop, which calls Step at the
    first opcode of the next script.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (EngineKept scriptCount ScriptIndex)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.PayToHash.Tail (here layout links)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I J : Word → Prop} {k : Site} {c : Cursor} {u : State}
  {v : View} {m heap : Memory} {vm : Word} {cost : Nat}

/-- The saved words of the frames in the names of the loop. -/
theorem saved_links (h : Holds m (base k.old) (links (base k.old) k.vm k.bp k.ra)) :
    SavedCalls m (child k.old) k.vm k.bp k.ra := by
  have at_ (x y : Word) (eq : 128 + x = y) : base k.old + x = child k.old + y := by
    rw [base, BitVec.add_assoc, eq]
  have get (x y z : Word) (eq : 128 + x = y) (at_' : readLE m (base k.old + x) 8 = z) :
      readLE m (child k.old + y) 8 = z := by
    rw [← at_ x y eq]
    exact at_'
  simp only [Holds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at h
  obtain ⟨-, low, loop, engine, sp, exe, vm, bp, ra⟩ := h
  exact ⟨get _ _ _ (by decide) ra, get _ _ _ (by decide) bp, get _ _ _ (by decide) exe,
    (get _ _ _ (by decide) sp).trans (at_ _ _ (by decide)), get _ _ _ (by decide) vm,
    get _ _ _ (by decide) loop, (get _ _ _ (by decide) low).trans (at_ _ _ (by decide)),
    get _ _ _ (by decide) engine⟩

/-- The return address of Step is not visible outside the frames. -/
theorem linked_read (m : Memory) (sp x : Word) {a : Word} {n : Nat}
    (gap : DisjointRead sp 440 a n) : readLE (storeLE 8 m (sp + 376) x) a n = readLE m a n :=
  (gap.storeField 376 8 (by decide)).read_store _ _

/-- The saved words after the prologue of Step. -/
theorem linked_saved {sp bp ra : Word} (saved : SavedCalls m sp vm bp ra) :
    SavedCalls (stepStores (storeLE 8 m (sp + 376) (btcdAMD64ExecuteLoopBase + 31)) sp vm) sp vm bp
      ra := by
  obtain ⟨a, b, c, d, e, _⟩ := saved
  simp (disch := decide) only [SavedCalls, stepStores, DisjointRead.read_field, Scan.read_eight, a,
    b, c, d, e]
  trivial

/-- The engine is at the start of the script of this cursor. -/
def Fresh (v : View) (c : Cursor) : Prop :=
  (v.script = (c.data, word c.bytes.length, c.cap) ∧ v.offset = 0 ∧ v.seen = 0xffffffff ∧
    v.ordinal = 0 ∧ v.counted = 0) ∧
  (v.index = c.index ∧ v.count = scriptCount c.index ∧ v.items = c.items) ∧
  (c.pos = 0 ∧ c.ordinal = 0 ∧ c.count = 0) ∧ ScriptIndex c.index ∧ 0 < c.bytes.length ∧
  v.cache = 0 ∧ v.fault = 0 ∧ v.program = 0

/-- Step is at the start of a script with the frames of Execute and the loop in
place. -/
theorem start_ready (w : World p H I m k.old k.g k.vm k.pair k.main k.depth)
    (script : ParseInput p (Around I k.old) m k.old k.g c.data c.cap c.bytes)
    (e : Engine p H ⟨base k.old, k.depth, layout.top⟩ J m k.vm k.main (v.fields k.main))
    (new : Fresh v c)
    (entry : u.pc = btcdAMD64EngineStepBase ∧ u.regs 4 = child k.old + 376 ∧
      u.regs 5 = child k.old + 400 ∧ u.regs 0 = k.vm ∧ u.regs 14 = k.g ∧ u.fsBase = k.fs ∧
      u.regs 46 = 0 ∧ u.regs 47 = 0)
    (saved : SavedCalls (stepStores u.mem (child k.old) k.vm) (child k.old) k.vm k.bp k.ra)
    (writes : Framed m u.mem (child k.old) 440) :
    Ready p H I k c u ∧ Since p H I k 0 1003 m u.mem := by
  obtain ⟨⟨slice, offset, seen, ordinal, counted⟩, ⟨index, count, items⟩, ⟨pos, zero, none⟩, which,
    some', -, fault, -⟩ := new
  have env := w.wide script
  have ctx := script_wide (H := H) script
  have access := env.access ctx
  have same (off n : Nat) (fits : off + n ≤ 440) :
      readLE u.mem (k.vm + word off) n = readLE m (k.vm + word off) n := by
    exact writes _ _ (access.apart.field off n fits)
  have field (q : Nat × Nat × Word) (mem : q ∈ v.fields k.main) :
      readLE u.mem (k.vm + word q.1) q.2.1 = q.2.2 :=
    (same _ _ (e.inside q mem)).trans (e.fields q mem)
  have kept : Preserved (Wide H I k.old) k.old 296 m u.mem := fun a n alive gap =>
    writes _ _ (separate (env.free a n alive gap))
  have tok (x y : Word) (eq : 176 + x = y) : k.vm + 176 + x = k.vm + y := by
    rw [BitVec.add_assoc, eq]
  have cap : word c.cap.toNat = c.cap := by simp [word]
  have head : Scan.Fresh u.mem (k.vm + 176) c.data (word c.bytes.length) (word c.cap.toNat) := by
    simp only [Prod.ext_iff] at slice
    rw [cap]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (field (176, 8, v.script.1) (by simp)).trans slice.1
    · rw [tok 8 184 (by decide)]
      exact (field (184, 8, v.script.2.1) (by simp)).trans slice.2.1
    · rw [tok 16 192 (by decide)]
      exact (field (192, 8, v.script.2.2) (by simp)).trans slice.2.2
    · rw [tok 28 204 (by decide)]
      exact (field (204, 4, v.offset) (by simp)).trans offset
    · rw [tok 32 208 (by decide)]
      exact (congrArg _ ((field (208, 4, v.seen) (by simp)).trans seen)).trans (by decide)
    · rw [tok 72 248 (by decide)]
      exact field (248, 8, 0) (by simp)
    · rw [tok 80 256 (by decide)]
      exact (field (256, 8, v.fault) (by simp)).trans fault
  have refl : Framed u.mem u.mem (child k.old) 440 := fun _ _ _ => rfl
  have input := head.input refl access.tables access.stackFlag (env.setup.after kept).disabled
    (fun i hi => (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi))
    (env.parser.afterTables ctx.outside kept)
  have top' (x y : Word) (eq : 288 + x = y) : k.vm + 288 + x = k.vm + y := by
    rw [BitVec.add_assoc, eq]
  have ready : PushReady (Wide H I k.old) m k.old k.fs k.vm k.main k.bp k.ra k.g c.data c.index
      c.bytes c.pos c.cap.toNat c.items c.ordinal (word c.count) u := by
    rw [pos, zero, none]
    refine ⟨entry, saved, kept, ⟨?_, ?_, which, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨some', ctx.valid⟩,
      input, ?_, ?_, ?_, ?_⟩
    · exact (field (152, 8, v.index) (by simp)).trans index
    · exact (field (136, 8, v.count) (by simp)).trans count
    · exact field (328, 8, 0) (by simp)
    · exact field (424, 8, 0) (by simp)
    · exact field (360, 8, 0) (by simp)
    · exact field (312, 1, 0) (by simp)
    · rw [top' 0 288 (by decide)]
      exact field (288, 8, k.main) (by simp)
    · rw [top' 8 296 (by decide)]
      exact (field (296, 8, word v.items) (by simp)).trans (by rw [items])
    · rw [top' 16 304 (by decide)]
      exact field (304, 8, word 1003) (by simp)
    · exact (field (256, 8, v.fault) (by simp)).trans fault
    · exact (field (160, 8, v.ordinal) (by simp)).trans ordinal
    · exact (congrArg _ ((field (208, 4, v.seen) (by simp)).trans seen)).trans (by decide)
    · exact (field (376, 8, v.counted) (by simp)).trans counted
  obtain ⟨frame, grown, world⟩ := w.stepped kept script
  refine ⟨⟨world, script_after script (kept_wide kept), ready.rebase⟩, frame, grown,
    fun off n fits _ _ _ => same off n fits, fun off n fits => ?_, w.cached kept⟩
  exact writes _ _ (env.outside.flip.field off n fits)

/-- Step returns to the loop, which calls it at the first opcode. -/
theorem start_script (w : World p H I u.mem k.old k.g k.vm k.pair k.main k.depth)
    (script : ParseInput p (Around I k.old) u.mem k.old k.g c.data c.cap c.bytes)
    (run : Runs (here + 1765) (base k.old) k.g u) (seg : u.fsBase = k.fs)
    (saved : Holds u.mem (base k.old) (links (base k.old) k.vm k.bp k.ra))
    (e : Engine p H ⟨base k.old, k.depth, layout.top⟩ J u.mem k.vm k.main (v.fields k.main))
    (new : Fresh v c) :
    CheckedArrives p u fun t => Ready p H I k c t ∧ Since p H I k 0 1003 u.mem t.mem := by
  have env := w.wide script
  have access := env.access (script_wide (H := H) script)
  obtain ⟨pc, rs, flags, m, fs⟩ := u
  obtain ⟨addr, sp, thread, lo, hi⟩ := run
  dsimp only at addr sp thread lo hi seg saved e w script env access ⊢
  subst addr
  have links := saved_links saved
  have run := callLock (r := rs) (f := flags) (fs := fs) access env.images.method.1
    env.images.loop.1 env.images.loop.2.1 links sp lo hi
  refine arrives_mono run fun t ⟨pc, top, frame, ptr, g, tls, lo, hi, mem⟩ => ?_
  exact start_ready w script e new
    ⟨pc, top, frame, ptr, g.trans thread, tls.trans seg, lo, hi⟩ (mem ▸ linked_saved links)
    fun a n gap => by rw [mem]; exact linked_read m _ _ gap

end BtcLean.Impl.ISA.X86.PayToHash
