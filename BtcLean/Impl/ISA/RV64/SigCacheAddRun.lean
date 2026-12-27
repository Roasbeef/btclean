import BtcLean.Impl.ISA.GoNest
import BtcLean.Impl.ISA.RV64.SigCacheCheck
import BtcLean.Impl.ISA.RV64.SigCacheContract
import BtcLean.Impl.ISA.RV64.SigCacheEvict
import BtcLean.Impl.ISA.RV64.SigCacheHash
import BtcLean.Impl.ISA.RV64.SigCachePlace
import BtcLean.Impl.ISA.RV64.SigCacheRelease

/-!
  # Every run of Add on RV64

  Add stores a signature and a key for a signature hash. It gives the map only
  an entry whose check passes, because its caller calls it only after such a
  check.

  Checked claims:
  * Add returns and changes nothing that its caller may rely on, if the runtime
    serves the lock and the map of the cache.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Method (Enters Runs)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (quad words)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages (btcdRV64Barrier)
open BtcLean.Impl.ISA.X86.SigCache (Valid)

set_option maxRecDepth 32768

namespace Add

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee depth : Nat} {sc M : Word}
  {I : Word → Prop} {start : Memory} {s : State} {hash sig key : List UInt8}

/-- The words of the entry in the order of the arguments. -/
abbrev entry (r : Nat → Word) (j : Nat) : Word := r (11 + j)

/-- The deferred function runs in the frame of the method and releases the
lock. -/
theorem released {sp g : Word} {D cost : Nat} {first : Memory} {l : Fields} {ret : Word} {t : State}
    {out : State → Prop} (tools : CacheTools p lib H d fee sc M)
    (code : ∀ t ∈ addCodes, Linked p I start t)
    (b : Stage p H layout [] sp g D I start first l cost t.mem) (known : (232, 8, sc) ∈ l)
    (at_ : Enters btcdRV64SigCacheAddDeferBase ret sp g t.mem t) (r26 : t.regs 26 = sp + 224)
    (even : ret &&& ~~~1 = ret) (deep : 16 + d ≤ D) (room : fee ≤ H.room t.mem)
    (next : ∀ v, Runs ret sp g v → Stage p H layout [] sp g D I start first l (cost + fee) v.mem →
      Served p lib out v) : Served p lib out t := by
  have f := b.kept.frame
  have closed : readLE t.mem (sp + 224 + 8) 8 = sc := by
    rw [BitVec.add_assoc]
    exact b.kept.holds (232, 8, sc) known
  have source : Source p H ⟨t.regs 2, D, 8⟩ t.mem (t.regs 26) 16 := by
    have inner := f.nest 224 16 (k := 0) (d := D) (top := 8) (by simp) (by decide)
      (show 224 + 16 ≤ 344 by decide)
      (by decide)
    have read := f.held.high f.held.read (off := 224) (n := 16)
      (show 224 + 16 ≤ 344 by decide)
    rw [show (⟨sp, D, layout.top⟩ : StackArea).sp - word 0 = sp from BitVec.sub_zero _] at inner
    rw [at_.run.stack, r26]
    exact .input inner read ((Near.span read).mono fun _ => .inr)
  refine (Release.release_run (at_.enter f (code _ (by simp [addCodes])) le_rfl (by decide) even)
    tools code ?_ source (by rw [r26]; exact closed) deep room).bind fun v ⟨back, leaves⟩ => ?_
  · rw [r26]
    exact (f.load (off := 224) (show 224 + 8 ≤ 344 by decide) rfl).1
  refine next v (at_.back back) (b.step (qs := []) ?_ nofun nofun)
  rw [← at_.run.stack]
  exact leaves

/-- Every run of the method with a signature and a key whose check passes. -/
theorem run (tools : CacheTools p lib H d fee sc M) (cache : CacheObject p H I start sc M)
    (code : ∀ t ∈ addCodes, Linked p I start t) (flag : DataAccess p.readable btcdRV64Barrier 4)
    (deep : 264 + d ≤ depth)
    (enter : GoEnter p H depth slots here btcdRV64SigCacheAdd I start s) (at_ : s.regs 10 = sc)
    (size : hash.length = 32) (value : Stored (s.regs 2 + 8) hash s.mem)
    (sigArg : SliceArg p H ⟨s.regs 2, depth, slots⟩ s.mem (s.regs 11) (s.regs 12) (s.regs 13) sig)
    (keyArg : SliceArg p H ⟨s.regs 2, depth, slots⟩ s.mem (s.regs 14) (s.regs 15) (s.regs 16) key)
    (valid : Valid hash sig key) (room : 6 * fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, slots - 8)] (6 * fee) s.mem t.mem)
      s := by
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 248)
    (rs := []) enter (show 248 + (depth - 248) ≤ depth by omega) (by decide)
  have main : Coded p I start := code _ (.head _)
  have back : s.regs 2 + 8 = sp + word 256 := by
    rw [← down, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [back] at value
  -- The arguments as sources for the frame.
  have below {ptr : Word} {n : Nat} (h : Source p H ⟨s.regs 2, depth, slots⟩ s.mem ptr n) :
      Source p H ⟨sp, depth - 248, 344⟩ s.mem ptr n := by
    have h := h.callee enter.frame.held (k := 248) (d := depth - 248) (top := 344)
      (by dsimp only; omega) (show 344 ≤ 248 + 96 by decide)
    rwa [show StackArea.callee ⟨s.regs 2, depth, slots⟩ 248 (depth - 248) 344 =
      ⟨sp, depth - 248, 344⟩ by rw [← down]; rfl] at h
  have sigSource := below sigArg.source
  have keySource := below keyArg.source
  -- The known words of the frame.
  let x : Nat → Word := entry s.regs
  let hashed : Fields := quad 256 (words s.mem (sp + word 256))
  let args : Fields := saved sc (s.regs 11) (s.regs 12) (s.regs 13) (s.regs 14) (s.regs 15)
    (s.regs 16) (s.regs 1)
  let Goal (t : State) : Prop := Back s t ∧
    GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, slots - 8)] (6 * fee) s.mem t.mem
  -- The return after the release of the lock.
  have home {l : Fields} {cost : Nat} {t : State}
      (b : Stage p H layout [] sp (s.regs 27) (depth - 248) I start s.mem l cost t.mem)
      (known : (0, 8, s.regs 1) ∈ l)
      (run : Runs (here + 462) sp (s.regs 27) t ∨ Runs (here + 482) sp (s.regs 27) t)
      (le : cost ≤ 6 * fee) : Served p lib Goal t := by
    refine .block (ends b main known enter.even run) fun u ⟨run, mem⟩ => .done ?_
    exact close (mem ▸ b.weaken le) run
  -- From the copy to the place on.
  have rest {l : Fields} {cost : Nat} {t : State} {e : Word}
      (b : Stage p H layout [] sp (s.regs 27) (depth - 248) I start s.mem (six 72 x ++ l) cost
        t.mem) (known : ∀ q ∈ armed sp sc, q ∈ l) (link : (0, 8, s.regs 1) ∈ l)
      (avoid : Segwit.Avoid l [(71, 1)] layout.top) (le : cost ≤ 5 * fee)
      (run : Runs (here + 396) sp (s.regs 27) t) (r10 : t.regs 10 = e) (slot : Slot p H e)
      (far : ∀ i, i < 48 → held ≤ (e + word i - sp).toNat) : Served p lib Goal t := by
    refine .block (written b main run r10 slot far known avoid) fun u ⟨c, at1, r26, _⟩ => ?_
    have left := c.effect.grown.room
    exact released tools code c (List.mem_append_right _ (known _ (by simp))) at1 r26 (by decide)
      (by omega) (by omega) fun v run c =>
        home c (List.mem_append_right _ link) (.inl run) (by omega)
  -- From the copy of the arguments on.
  have finish {cost : Nat} {t : State}
      (b : Stage p H layout [] sp (s.regs 27) (depth - 248) I start s.mem
        (armed sp sc ++ (hashed ++ args)) cost t.mem) (le : cost ≤ 3 * fee)
      (run : Runs (here + 318) sp (s.regs 27) t) (r5 : t.regs 5 = sc) : Served p lib Goal t := by
    replace b := b.forget (l' := args ++ (hashed ++ armed sp sc)) fun q mem => by
      simp only [List.mem_append] at mem ⊢
      tauto
    refine .block (place b main run r5 (of_decide_eq_true rfl) cache
      (code _ (by simp [addCodes]))) fun t1 ⟨c1, at1, y10, y11, y12⟩ => ?_
    have left1 := c1.effect.grown.room
    refine c1.ask at1 (tools.assign hash sig key size valid) (code _ (by simp [addCodes]))
      (by omega) le_rfl (by decide) ⟨y10, y11, by rw [y12, at1.run.stack], ?_, ?_⟩ (by omega)
      fun t2 run2 ⟨leaves, slot⟩ => ?_
    · rw [at1.run.stack]
      exact stored_quad c1.kept.holds (fun _ one => List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ one))) size value
    · rw [at1.run.stack]
      have now {ptr : Word} {bytes : List UInt8}
          (source : Source p H ⟨sp, depth - 248, layout.top⟩ s.mem ptr bytes.length)
          (value : Stored ptr bytes s.mem) : Stored ptr bytes t1.mem := fun i hi =>
        (c1.same source (fun _ => nofun) i hi).trans (value i hi)
      have span {ptr : Word} {n : Nat}
          (source : Source p H ⟨sp, depth - 248, layout.top⟩ s.mem ptr n) :
          Span (Fixed p H held sp t1.mem) ptr n := fixed_source c1.kept.frame (c1.source source)
      have word_ (off : Nat) (v : Word) (known : (off, 8, v) ∈ six 72 x) :
          readLE t1.mem (sp + word off) 8 = v :=
        c1.kept.holds (off, 8, v) (List.mem_append_left _ known)
      refine ⟨slice_words (word_ 72 (s.regs 11) (by simp [x])) ?_ ?_ sigArg.room (span sigSource)
        (now sigSource (stored_slice sigArg.bytes)), slice_words ?_ ?_ ?_ keyArg.room
        (span keySource) (now keySource (stored_slice keyArg.bytes))⟩
      all_goals simp only [BitVec.add_assoc]
      · exact word_ 80 _ (by simp [x, ← sigArg.size])
      · exact word_ 88 _ (by simp [x])
      · exact word_ 96 _ (by simp [x])
      · exact word_ 104 _ (by simp [x, ← keyArg.size])
      · exact word_ 112 _ (by simp [x])
    have c2 := c1.left at1 leaves (of_decide_eq_true rfl) (by decide)
    have far := slot.far c2.kept.frame
    have left2 := c2.effect.grown.room
    refine .block (placed c2 main run2 rfl slot (of_decide_eq_true rfl) flag
      (code _ (by simp [addCodes]))) fun t3 h => ?_
    have armed_ : ∀ q ∈ armed sp sc, q ∈ args ++ (hashed ++ armed sp sc) := fun _ one =>
      List.mem_append_right _ (List.mem_append_right _ one)
    rcases h with ⟨c3, run3, r10⟩ | ⟨c3, at3, z10, z11, z12⟩
    · exact rest c3 armed_ (by simp) (of_decide_eq_true rfl) (by omega) run3 r10
        slot far
    have left3 := c3.effect.grown.room
    refine c3.ask at3 tools.barrier (code _ (by simp [addCodes])) (by omega) le_rfl (by decide)
      ⟨z10, by rw [z11]; exact slot, by rw [z12, at3.run.stack]⟩ (by omega)
      fun t4 run4 leaves => ?_
    have c4 := c3.left at3 leaves (of_decide_eq_true rfl) (by decide)
    refine .block (noted c4 main run4) fun t5 ⟨c5, run5, r10⟩ => ?_
    exact rest c5 armed_ (by simp) (of_decide_eq_true rfl) (by omega) run5 r10
      slot far
  refine .block (invoke (b.known 256 (by decide)) main run rfl at_ rfl rfl rfl rfl rfl rfl cache
    (code _ (by simp [addCodes]))) fun t1 ⟨c1, at1, x10⟩ => ?_
  have left1 := c1.effect.grown.room
  refine c1.ask at1 tools.lock (code _ (by simp [addCodes])) (by omega) (by decide) (by decide)
    x10 (by omega) fun t2 run2 leaves => ?_
  have c2 := c1.left at1 leaves (of_decide_eq_true rfl) (by decide)
  refine .block (locked c2 main run2 (by simp) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    cache (code _ (by simp [addCodes]))) fun t3 ⟨c3, h⟩ => ?_
  have left3 := c3.effect.grown.room
  rcases h with ⟨run3, r26⟩ | ⟨run3, r5⟩ | ⟨at3, y10, y11, y12⟩
  · refine .block (skipped c3 main run3 (fun _ => List.mem_append_left _) r26
      (of_decide_eq_true rfl)) fun t4 ⟨c4, at4, r26⟩ => ?_
    have left4 := c4.effect.grown.room
    exact released tools code c4 (by simp) at4 r26 (by decide) (by omega) (by omega)
      fun v run c => home c (by simp) (.inr run) (by omega)
  · exact finish c3 (by omega) run3 r5
  refine c3.ask at3 tools.next (code _ (by simp [addCodes])) (by omega) le_rfl (by decide)
    ⟨y10, y11, by rw [y12, at3.run.stack]⟩ (by omega) fun t4 run4 ⟨leaves, key⟩ => ?_
  rw [at3.run.stack] at key
  have c4 := c3.visit (parts := [(120, 96), (8, 24)]) (by
    rw [← at3.run.stack]
    exact leaves) (of_decide_eq_true rfl) (by decide)
  have left4 := c4.effect.grown.room
  refine .block (evict c4 main run4 (by simp) (of_decide_eq_true rfl) rfl key cache
    (code _ (by simp [addCodes]))) fun t5 ⟨c5, h⟩ => ?_
  have left5 := c5.effect.grown.room
  rcases h with run5 | ⟨at5, z10, z11, z12⟩
  · exact .block (again c5 main run5 (by simp)) fun t6 ⟨c6, run6, r5⟩ =>
      finish c6 (by omega) run6 r5
  refine c5.ask at5 tools.delete (code _ (by simp [addCodes])) (by omega) le_rfl (by decide)
    ⟨z10, z11, by rw [z12, at5.run.stack]⟩ (by omega) fun t6 run6 leaves => ?_
  have c6 := c5.left at5 leaves (of_decide_eq_true rfl) (by decide)
  exact .block (again c6 main run6 (by simp)) fun t7 ⟨c7, run7, r5⟩ => finish c7 (by omega) run7 r5

end Add

end BtcLean.Impl.ISA.RV64.SigCache
