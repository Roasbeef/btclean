import BtcLean.Impl.ISA.GoNest
import BtcLean.Impl.ISA.RV64.SigCacheHash
import BtcLean.Impl.ISA.X86.SigCacheEvict
import BtcLean.Impl.ISA.X86.SigCacheRelease
import BtcLean.Impl.ISA.X86.SigCacheStore

/-!
  # Every run of Add on x86-64

  Add takes the lock, evicts an old entry from a full map, stores the new
  entry and releases the lock through its deferred function. The contract for
  the map only takes entries whose check passes, so Add only needs the check
  of its arguments.

  Checked claims:
  * The deferred function runs in the frame of the method and releases the
    lock.
  * Every run of the method with a check that passes returns. It calls the
    runtime at most six times, so it takes at most six times the fee of one
    call from the heap.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SigCache (Entry)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (quad words)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Add

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee depth : Nat} {sc M : Word}
  {I : Word → Prop} {start : Memory} {s : State} {hash sig key : List UInt8}

/-- A source for a frame of `n` bytes consists of bytes that the map may rely
on. -/
theorem fixed_source {sp g ptr : Word} {D n k : Nat} {m : Memory}
    (f : GoFrame p H ⟨sp, D, n⟩ g I start m) (source : Source p H ⟨sp, D, n⟩ m ptr k) :
    Span (Fixed p H n sp m) ptr k :=
  ⟨source.1.1, fun i hi => ⟨source.1.2 i hi, source.2.1.2 i hi,
    f.held.off_base (source.2.2.2 i hi) le_rfl⟩⟩

/-- The deferred function runs in the frame of the method and releases the
lock. The method continues at the return address with its known words. -/
theorem released {sp g ret : Word} {D cost : Nat} {first m : Memory} {l : Fields} {t : State}
    {out : State → Prop} (tools : CacheTools p lib H d fee sc M)
    (code : ∀ t ∈ addCodes, Linked p I start t) (user : Canonical p)
    (h : Kept p H layout sp g D I start first l cost m) (known : (224, 8, sc) ∈ l)
    (at_ : Enters btcdAMD64SigCacheAddDeferBase ret sp g m t) (r2 : t.regs 2 = sp + 216)
    (canonical : ret.toNat < 2 ^ 47) (deep : 32 + d ≤ D) (room : fee ≤ H.room t.mem)
    (next : ∀ v, Runs ret sp g v → Kept p H layout sp g D I start first l (cost + fee) v.mem →
      Served p lib out v) : Served p lib out t := by
  have e := h.entered at_ (by omega)
  have read := e.frame.held.high e.frame.held.read (off := 216) (n := 16)
    (show 216 + 16 ≤ 344 by decide)
  have inner := e.frame.nest 216 16 (k := 8) (d := D - 8) (top := 8)
    (show 8 + (D - 8) ≤ D by omega) (by decide) (show 216 + 16 ≤ 344 by decide) (by decide)
  have source : Source p H ⟨t.regs 4, D - 8, 8⟩ t.mem (t.regs 2) 16 := by
    rw [at_.1.stack, r2]
    exact .input inner read ((Near.span read).mono fun _ => .inr)
  have closed : readLE t.mem (t.regs 2 + 8) 8 = sc := by
    rw [r2, BitVec.add_assoc]
    exact e.holds (224, 8, sc) known
  refine (Release.release_run (at_.enter h.frame (code _ (by simp [addCodes]))
    (show 8 + (D - 8) ≤ D by omega) (by decide) canonical) tools code user source closed
    (by omega) room).bind fun v ⟨back, leaves⟩ => ?_
  have effect := at_.effect (qs := []) h.frame (by omega) leaves nofun
  exact next v (at_.back back) (h.step (rs := []) effect (fun q mem => ⟨h.inside q mem, nofun⟩)
    nofun)

/-- The return address and the hash are the arguments of the assignment. -/
theorem assign_args (sp : Word) :
    sp - 8 + 8 = sp ∧ sp - 8 + 72 = sp + 64 ∧ sp - 8 + 264 = sp + word 256 ∧
      sp + 256 = sp - 8 + 264 := by
  rw [word]
  refine ⟨BitVec.sub_add_cancel _ _, ?_, ?_, ?_⟩ <;> bv_decide

/-- The key that the method copied is the argument of the deletion. -/
theorem delete_arg (sp : Word) : sp + 31 = sp - 8 + 39 := by bv_decide

/-- Every run of the method with a signature and a key whose check passes. -/
theorem run (tools : CacheTools p lib H d fee sc M) (cache : CacheObject p H I start sc M)
    (code : ∀ t ∈ addCodes, Linked p I start t) (user : Canonical p)
    (flag : Span p.readable collecting 4) (deep : 280 + d ≤ depth)
    (enter : GoEnter p H depth slots here btcdAMD64SigCacheAdd I start s) (at_ : s.regs 0 = sc)
    (size : hash.length = 32) (value : Stored (s.regs 4 + 8) hash s.mem)
    (sigArg : SliceArg p H ⟨s.regs 4, depth, slots⟩ s.mem (s.regs 3) (s.regs 1) (s.regs 7) sig)
    (keyArg : SliceArg p H ⟨s.regs 4, depth, slots⟩ s.mem (s.regs 6) (s.regs 8) (s.regs 9) key)
    (valid : Valid hash sig key) (room : 6 * fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] (6 * fee) s.mem t.mem)
      s := by
  have main : Coded p I start := code _ (.head _)
  have opened := Kept.opening (L := layout) (d := depth - 248) enter
    (show 248 + (depth - 248) ≤ depth by omega) (by decide)
  obtain ⟨sp, down⟩ : ∃ sp, s.regs 4 - word 248 = sp := ⟨_, rfl⟩
  rw [down] at opened
  have rise : s.regs 4 = sp + word 248 := by rw [← down, BitVec.sub_add_cancel]
  have back : s.regs 4 + 8 = sp + word 256 := by rw [rise, word, word]; bv_decide
  have run : Runs here (sp + word 248) (s.regs 14) s := rise ▸ enter.run
  rw [back] at value
  -- The arguments as sources for the frame.
  have below {ptr : Word} {n : Nat} (h : Source p H ⟨s.regs 4, depth, slots⟩ s.mem ptr n) :
      Source p H ⟨sp, depth - 248, 344⟩ s.mem ptr n := by
    have h := h.callee enter.frame.held (k := 248) (d := depth - 248) (top := 344)
      (by dsimp only; omega) (show 344 ≤ 248 + 96 by decide)
    rwa [show StackArea.callee ⟨s.regs 4, depth, slots⟩ 248 (depth - 248) 344 =
      ⟨sp, depth - 248, 344⟩ by rw [← down]; rfl] at h
  have sigSource := below sigArg.source
  have keySource := below keyArg.source
  -- The return after the release of the lock.
  have home {l : Fields} {cost : Nat} {t : State}
      (b : Kept p H layout sp (s.regs 14) (depth - 248) I start s.mem l cost t.mem)
      (known : (248, 8, readLE s.mem (s.regs 4) 8) ∈ l)
      (run : Runs (here + 519) sp (s.regs 14) t ∨ Runs (here + 543) sp (s.regs 14) t)
      (le : cost ≤ 6 * fee) :
      Served p lib (fun t => Back s t ∧
        GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] (6 * fee) s.mem t.mem)
        t := by
    have last (u : State) (run : Runs (readLE s.mem (s.regs 4) 8) (sp + word 256) (s.regs 14) u)
        (mem : u.mem = t.mem) : Back s u ∧
        GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] (6 * fee) s.mem u.mem := by
      rw [← down] at b
      refine ⟨by rw [Back, back]; exact run, ?_⟩
      rw [mem]
      exact Kept.close enter (b.weaken le) (show 248 ≤ depth by omega)
    rcases run with run | run
    · exact .block (ended b main user enter.canonical run known) fun u ⟨run, mem⟩ =>
        .done (last u run mem)
    · exact .block (cleared b main user enter.canonical run known) fun u ⟨run, mem⟩ =>
        .done (last u run mem)
  -- The known words of the frame.
  let hashed : Fields := quad 256 (words s.mem (sp + word 256))
  let args : Fields := saved sc (s.regs 3) (s.regs 1) (s.regs 7) (s.regs 6) (s.regs 8) (s.regs 9)
    (readLE s.mem (s.regs 4) 8)
  let ent : Fields := entry (s.regs 3) (s.regs 1) (s.regs 7) (s.regs 6) (s.regs 8) (s.regs 9)
  -- From the copy to the place on.
  have rest {l : Fields} {cost : Nat} {t : State} {a : Word}
      (b : Kept p H layout sp (s.regs 14) (depth - 248) I start s.mem l cost t.mem)
      (sub : ∀ q ∈ armed sp sc ++ (ent ++ (args ++ hashed)), q ∈ l) (le : cost ≤ 5 * fee)
      (run : Runs (here + 468) sp (s.regs 14) t) (r0 : t.regs 0 = a) (slot : Slot p H a) :
      Served p lib (fun t => Back s t ∧
        GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] (6 * fee) s.mem t.mem)
        t := by
    refine .block (filled (b.forget sub) main user (by omega) run r0 slot (of_decide_eq_true rfl))
      fun u ⟨m, c, at1, r2⟩ => ?_
    have left := (c.entered at1 (by omega)).effect.grown.room
    exact released tools code user c (by simp) at1 r2 (by decide) (by omega) (by omega)
      fun v run c => home c (by simp [args]) (.inl run) (by omega)
  -- From the copy of the arguments on.
  have finish {cost : Nat} {t : State}
      (b : Kept p H layout sp (s.regs 14) (depth - 248) I start s.mem
        (armed sp sc ++ (hashed ++ args)) cost t.mem) (le : cost ≤ 3 * fee)
      (run : Runs (here + 316) sp (s.regs 14) t) (r1 : t.regs 1 = sc) :
      Served p lib (fun t => Back s t ∧
        GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] (6 * fee) s.mem t.mem)
        t := by
    replace b := b.forget (l' := args ++ (hashed ++ armed sp sc)) fun q mem => by
      simp only [List.mem_append] at mem ⊢
      tauto
    refine .block (build b main user (by omega) run r1 (of_decide_eq_true rfl) cache)
      fun t1 ⟨m1, c1, at1, y0, y3, y1⟩ => ?_
    have e1 := c1.entered at1 (by omega)
    have left1 := e1.effect.grown.room
    have stack1 : t1.regs 4 = sp - 8 := at1.1.stack
    have ⟨up8, up72, up264, up256⟩ := assign_args sp
    have hash1 : Stored (t1.regs 4 + 264) hash t1.mem := by
      rw [stack1, up264]
      exact RV64.SigCache.stored_quad e1.holds (fun _ one => List.mem_append_right _
        (List.mem_append_left _ one)) size value
    have now {ptr : Word} {bytes : List UInt8}
        (source : Source p H ⟨sp, depth - 248, layout.top⟩ s.mem ptr bytes.length)
        (value : Stored ptr bytes s.mem) : Stored ptr bytes t1.mem := fun i hi =>
      (e1.same source i hi).trans (value i hi)
    have span {ptr : Word} {n : Nat}
        (source : Source p H ⟨sp, depth - 248, layout.top⟩ s.mem ptr n) :
        Span (Fixed p H held sp t1.mem) ptr n := fixed_source e1.frame (e1.source source)
    have word_ (off : Nat) (v : Word) (known : (off, 8, v) ∈ ent) :
        readLE t1.mem (sp + word off) 8 = v :=
      e1.holds (off, 8, v) (List.mem_append_left _ (List.mem_append_left _ known))
    have made : Entry (Fixed p H held (t1.regs 4 + 8) t1.mem) t1.mem (t1.regs 4 + 72) sig key := by
      rw [stack1, up8, up72]
      refine ⟨RV64.SigCache.slice_words (word_ 64 (s.regs 3) (by simp [ent])) ?_ ?_ sigArg.room
        (span sigSource) (now sigSource (RV64.SigCache.stored_slice sigArg.bytes)),
        RV64.SigCache.slice_words ?_ ?_ ?_ keyArg.room (span keySource)
        (now keySource (RV64.SigCache.stored_slice keyArg.bytes))⟩
      all_goals simp only [BitVec.add_assoc]
      · exact word_ 72 _ (by simp [ent, ← sigArg.size])
      · exact word_ 80 _ (by simp [ent])
      · exact word_ 88 _ (by simp [ent])
      · exact word_ 96 _ (by simp [ent, ← keyArg.size])
      · exact word_ 104 _ (by simp [ent])
    refine c1.ask at1 (tools.assign hash sig key size valid) (code _ (by simp [addCodes]))
      (by omega) (by decide) (by decide) ⟨y0, y3, by rw [y1, stack1, up256], hash1, made⟩
      (by omega) fun t2 run2 ⟨spares, slot⟩ => ?_
    have c2 := c1.left at1 (by omega) spares (of_decide_eq_true rfl) (by decide)
    have left2 := c2.effect.grown.room
    refine .block (marked c2 main user (by omega) run2 flag slot (of_decide_eq_true rfl))
      fun t3 h3 => ?_
    rcases h3 with ⟨c3, run3, r0⟩ | ⟨m3, c3, at3, z0, z3, z1⟩
    · exact rest c3 (fun q mem => by
        simp only [List.mem_append] at mem ⊢
        tauto) (by omega) run3 r0 slot
    have left3 := (c3.entered at3 (by omega)).effect.grown.room
    refine c3.ask at3 tools.barrier (code _ (by simp [addCodes])) (by omega) (by decide)
      (by decide) ⟨z0, by rw [z3]; exact slot, by rw [z1, at3.1.stack, up72]⟩ (by omega)
      fun t4 run4 spares4 => ?_
    have c4 := c3.left at3 (by omega) spares4 (of_decide_eq_true rfl) (by decide)
    refine .block (moved c4 main user run4 (.head _)) fun t5 ⟨c5, run5, r0⟩ => ?_
    exact rest c5 (fun q mem => by
      simp only [List.mem_append] at mem ⊢
      exact List.mem_cons_of_mem _ (by simp only [List.mem_append]; tauto)) (by omega) run5 r0
      slot
  refine .block (invoke (opened.known 256 (by decide)) main user (by omega) run at_ rfl rfl rfl
    rfl rfl rfl cache) fun t1 ⟨m1, c1, at1, x0⟩ => ?_
  have left1 := (c1.entered at1 (by omega)).effect.grown.room
  refine c1.ask at1 tools.lock (code _ (by simp [addCodes])) (by omega) (by decide) (by decide)
    x0 (by omega) fun t2 run2 spares2 => ?_
  have c2 := c1.left at1 (by omega) spares2 (of_decide_eq_true rfl) (by decide)
  refine .block (locked c2 main user (by omega) run2 (by simp) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) cache) fun t3 h3 => ?_
  rcases h3 with ⟨c3, ⟨run3, r2⟩ | ⟨run3, r1⟩⟩ | ⟨m3, c3, at3, y0, y3, y1⟩
  · refine .block (empty c3 main user (by omega) run3 r2 (of_decide_eq_true rfl))
      fun t4 ⟨m4, c4, at4, r2'⟩ => ?_
    have left4 := (c4.entered at4 (by omega)).effect.grown.room
    exact released tools code user c4 (by simp) at4 r2' (by decide) (by omega) (by omega)
      fun v run c => home c (by simp) (.inr run) (by omega)
  · exact finish c3 (by omega) run3 r1
  have left3 := (c3.entered at3 (by omega)).effect.grown.room
  refine c3.ask at3 tools.next (code _ (by simp [addCodes])) (by omega) (by decide) (by decide)
    ⟨y0, y3, by rw [y1, at3.1.stack, slot_120]; rfl⟩ (by omega) fun t4 run4 ⟨spares4, key⟩ => ?_
  rw [at3.1.stack, slot_120] at key
  have c4 := c3.visit at3 (by omega) spares4 (of_decide_eq_true rfl) (by decide)
  have left4 := c4.effect.grown.room
  refine .block (iterated c4 main user (by omega) run4 (by simp) (of_decide_eq_true rfl) cache
    fun ne => (key ne).1) fun t5 h5 => ?_
  rcases h5 with ⟨c5, run5⟩ | ⟨m5, c5, at5, z0, z3, z1⟩
  · exact .block (reloaded c5 main user run5 (by simp)) fun t6 ⟨c6, run6, r1⟩ =>
      finish c6 (by omega) run6 r1
  have left5 := (c5.entered at5 (by omega)).effect.grown.room
  refine c5.ask at5 tools.delete (code _ (by simp [addCodes])) (by omega) (by decide) (by decide)
    ⟨z0, z3, by rw [z1, at5.1.stack, delete_arg]⟩ (by omega) fun t6 run6 spares6 => ?_
  have c6 := c5.left at5 (by omega) spares6 (of_decide_eq_true rfl) (by decide)
  exact .block (reloaded c6 main user run6 (by simp)) fun t7 ⟨c7, run7, r1⟩ =>
    finish c7 (by omega) run7 r1

end Add

end BtcLean.Impl.ISA.X86.SigCache
