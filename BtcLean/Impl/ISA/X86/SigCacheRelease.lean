import BtcLean.Impl.ISA.X86.GoAsk
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.SigCacheLinked
import BtcLean.Impl.ISA.X86.SigCacheTools

/-!
  # The deferred function of the method Add of btcd's signature cache on x86-64

  Add defers the release of the lock. The compiler makes this function for it.
  Its closure holds the address of the cache, and the function gets the
  address of the closure in RDX.

  Checked claims:
  * Every run releases the lock, returns and changes nothing that its caller
    may rely on.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Release

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64SigCacheAddDeferBase

/-- The code of the function. -/
abbrev Coded (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Linked p I start (here, btcdAMD64SigCacheAddDefer)

/-- The frame of the function. It has no argument. -/
abbrev layout : Layout := ⟨16, 0⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link sc M ptr : Word}
  {depth d fee : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The function loads the address of the cache from its closure and calls the
release of the lock. -/
theorem asks (h : Kept p H layout sp g depth I start first [(16, 8, link)] 0 s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 16) g s) (r2 : s.regs 2 = ptr)
    (source : Source p H ⟨sp, depth, layout.top⟩ first ptr 16)
    (closed : readLE first (ptr + 8) 8 = sc) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(16, 8, link)] 0 m ∧
      Enters btcdAMD64RWMutexUnlockBase (here + 23) sp g m u ∧ u.regs 0 = sc := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 16 8 [(16, 8, link)]
  have value : readLE _ (ptr + 8) 8 = sc := (h.load source 8 8 (by decide)).trans closed
  simp only [r2, value]
  exact ⟨by simpa using user.read (source.1.field 8 8 (by decide)), h.below user deep,
    by dsimp only; decide, _, .refl, _, h, ⟨⟨by dsimp only; decide, by simp [put],
      by simp [put, run.thread], by simp [put, run.low], by simp [put, run.high]⟩, rfl⟩,
    by simp [put]⟩

/-- After the release the function returns. -/
theorem leaves {cost : Nat}
    (h : Kept p H layout sp g depth I start first [(16, 8, link)] cost s.mem)
    (code : Coded p I start) (user : Canonical p) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 23) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 24) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 16#64) 8 = link := h.holds (16, 8, link) (.head _)
  go_step text run [link']
  exact ⟨h.get user 8 8 (by decide), h.get user 16 8 (by decide), canonical,
    ⟨rfl, by simp [put], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩⟩

/-- Every run releases the lock and changes nothing that its caller may rely
on. -/
theorem release_run (enter : GoEnter p H depth 8 here btcdAMD64SigCacheAddDefer I start s)
    (tools : CacheTools p lib H d fee sc M) (codes : ∀ t ∈ addCodes, Linked p I start t)
    (user : Canonical p) (source : Source p H ⟨s.regs 4, depth, 8⟩ s.mem (s.regs 2) 16)
    (closed : readLE s.mem (s.regs 2 + 8) 8 = sc) (deep : 24 + d ≤ depth)
    (room : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Spares p H fee (fun _ => []) s t) s := by
  have code : Coded p I start := codes _ (.tail _ (.head _))
  have kept := Kept.opening (L := layout) (d := depth - 16) enter
    (show 16 + (depth - 16) ≤ depth by omega) (by decide)
  obtain ⟨sp, down⟩ : ∃ sp, s.regs 4 - word 16 = sp := ⟨_, rfl⟩
  rw [down] at kept
  have rise : s.regs 4 = sp + word 16 := by rw [← down, BitVec.sub_add_cancel]
  have back : s.regs 4 + 8 = sp + word 24 := by rw [rise, word, word]; bv_decide
  have lower : Source p H ⟨sp, depth - 16, layout.top⟩ s.mem (s.regs 2) 16 := by
    have h := source.callee enter.frame.held (k := 16) (d := depth - 16) (top := 24)
      (by dsimp only; omega) (show 24 ≤ 16 + 8 by decide)
    rwa [show StackArea.callee ⟨s.regs 4, depth, 8⟩ 16 (depth - 16) 24 = ⟨sp, depth - 16, 24⟩ by
      rw [← down]; rfl] at h
  refine .block (asks kept code user (by omega) (rise ▸ enter.run) rfl lower closed)
    fun u ⟨m, h, at_, r0⟩ => ?_
  have left := (h.entered at_ (by omega)).effect.grown.room
  refine h.ask at_ tools.unlock (codes _ (by simp [addCodes])) (by omega) (by decide) (by decide)
    r0 (by omega) fun v run gone => ?_
  have h := h.left at_ (by omega) gone (of_decide_eq_true rfl) (by decide)
  refine .block (leaves h code user enter.canonical run) fun w ⟨run, same⟩ => .done ?_
  rw [← same, ← down] at h
  have effect := Kept.close enter h (show 16 ≤ depth by omega)
  refine ⟨by rw [Back, back]; exact run, (effect.wider le_rfl fun x _ _ r mem => ?_).weaken
    (by omega)⟩
  obtain rfl : r = (s.regs 4 + 8, 0) := by simpa using mem
  exact Nat.zero_le _

end Release

end BtcLean.Impl.ISA.X86.SigCache
