import BtcLean.Impl.ISA.RV64.SchnorrCheck
import BtcLean.Impl.ISA.RV64.SigCacheRun

/-!
  # CheckSignature of btcd on RV64 with a signature cache

  With a cache CheckSignature calls the method checkSignature of the cache,
  which returns the verdict of verifySigCheck. The callers of CheckSignature
  grant it no argument slots, and the slots of the method lie in the frame of
  CheckSignature.

  Checked claims:
  * With a cache the routine calls its method and returns what it returns.
  * Every run from the entry with a cache that finds only checks that pass
    returns the verdict of verifySigCheck, for any kind of check.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.HashSet (moveJump)
open BtcLean.Impl.ISA.RV64.Method (from_pc)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn put)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigCache (Valid)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link : Word}
  {D dc dv fee feeV : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {key sig hash : List UInt8} {v : Bool} {T : Memory → Memory → Prop}

/-- From its entry with a cache in register 10, CheckSignature calls the method
checkSignature of the cache with both registers unchanged. -/
theorem dispatchEnter
    (code : Linked p I start (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (h : GoLocals writerAssert p H ⟨S, D, 0⟩ g I start start [] [] 0 s.mem) (deep : 24 ≤ D)
    (pc : s.pc = btcdRV64CheckSignatureBase) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (cache : s.regs 10 ≠ 0) :
    CheckedArrives p s fun u =>
      ReadyIn 24 [(0, 24)] p H (S - word 24) g (D - 24) I start start here [(0, 8, link)] 0 u ∧
        u.regs 1 = btcdRV64CheckSignatureBase + 40 ∧ u.regs 10 = s.regs 10 ∧
        u.regs 11 = s.regs 11 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 24, D - 24, 24⟩ g I start start [(0, 24)] [] 0
      s.mem := h.deeper (k := 24) deep rfl
  have base : S + -24 = S - word 24 := (BitVec.sub_eq_add_neg _ _).symm
  have linkAt {pc w : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
      (h : GoLocals writerAssert p H ⟨S - word 24, D - 24, 24⟩ g I start start [(0, 24)] [] 0 m)
      (run : ∀ q, GoLocals writerAssert p H ⟨S - word 24, D - 24, 24⟩ g I start start [(0, 24)]
        [(0, 8, w)] 0 q → Text.Mapped btcdRV64CheckSignatureBase btcdRV64CheckSignature q →
          CheckedArrives p ⟨pc, r, q⟩ post) :
      DataAccess p.writable (S - word 24) 8 ∧
        CheckedArrives p ⟨pc, r, storeLE 8 m (S - word 24) w⟩ post := by
    have done := put (w := w) h code 0 8 (List.forall_mem_nil _) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) run
    rwa [show S - word 24 + word 0 = S - word 24 from BitVec.add_zero _] at done
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkAt seat fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkAt (seat.forget (List.forall_mem_nil _)) fun m1 seat text => ?_
  rv_window text ex
  rw [ite_eq_right (by simpa using cache)]
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, by change _ + _ = _; decide, rfl,
    rfl⟩

/-- After the method of the cache CheckSignature returns its result to its
caller, with the memory unchanged. -/
theorem dispatchBack (f : GoFrame p H ⟨sp, D, 24⟩ g I start s.mem)
    (linked : Linked p I start (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (pc : s.pc = btcdRV64CheckSignatureBase + 40)
    (stack : s.regs 2 = sp) (thread : s.regs 27 = g) (cell : readLE s.mem sp 8 = link)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = g ∧
      t.regs 10 = s.regs 10 ∧ t.mem = s.mem := by
  refine from_pc pc ?_
  have text := linked.now f
  have ex := linked.1
  dsimp only at text ex
  have get := f.load (off := 0) (by dsimp only; omega) rfl
  rw [show (⟨sp, D, 24⟩ : StackArea).sp + word 0 = sp from BitVec.add_zero _] at get
  rv_window text ex
  simp only [stack, cell]
  exact ⟨get, even, trivial, thread, trivial⟩

/-- Every run of CheckSignature with a cache that finds only checks that pass
returns the verdict `v` of verifySigCheck. The check passes if the cache holds
it, and then `v` is true. -/
theorem dispatch_run (carries : Carries p H T)
    (check : Linked p I s.mem (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (code : Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (frame : GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 160 + dc ≤ D ∧ 160 + dv ≤ D)
    (pc : s.pc = btcdRV64CheckSignatureBase) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (cache : Cache p lib H dc fee I s.mem (s.regs 10)) (nonzero : s.regs 10 ≠ 0)
    (moves : Moves p lib) (move : Linked p I s.mem (btcdRV64MemmoveBase, btcdRV64Memmove))
    (jump : Linked p I s.mem moveJump)
    (record : CheckRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 11) key sig hash)
    (size : hash.length = 32)
    (verify : ∀ t, GoEnter p H dv 8 btcdRV64VerifySigCheckBase btcdRV64VerifySigCheck I s.mem t →
      t.regs 10 = s.regs 11 → writerAssert.Cached p H t.mem → feeV ≤ H.room t.mem →
      Served p lib (fun w => Back t w ∧ w.regs 10 &&& 0xff = (if v then 1 else 0) ∧
        GoSpent H (t.regs 2) [] feeV t.mem w.mem ∧ T t.mem w.mem) t)
    (sure : Valid hash sig key ↔ v = true) (room : fee + feeV + fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 10 = (if v then 1 else 0) ∧
      GoSpent H (s.regs 2) [] (fee + feeV + fee) s.mem t.mem ∧ T s.mem t.mem) s := by
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem [] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (dispatchEnter check base (by omega) pc rfl rfl rfl nonzero)
    fun t ⟨ht, t1, t10, t11⟩ => ?_
  have inner := ht.locals.frame
  have left := ht.locals.effect.grown.room
  have below := ((ht.locals.forget (List.forall_mem_nil _)).higher (k := 24)
    (a := ⟨s.regs 2, D, 0⟩) (area := []) (l := []) frame (by dsimp only; omega)).effect
  have enter : GoEnter p H (D - 24) 24 here btcdRV64SigCacheCheck I s.mem t :=
    ⟨ht.pc, cache.check.now inner, by rw [t1]; decide, by rw [ht.stack, ht.thread]; exact inner⟩
  refine (method_run carries enter (t10.symm ▸ cache) moves move jump code
    (dv := dv) (by omega) ht.locals.cached (by rw [t11]; exact record) size
    (fun u e at_ => verify u e (at_.trans t11)) sure (by omega)).bind
    fun u ⟨back, bit, spent, kept⟩ => ?_
  rw [ht.stack] at spent
  have known := ht.know (0, 8, _) (.head _)
  dsimp only at known
  rw [show s.regs 2 - word 24 + word 0 = s.regs 2 - word 24 from BitVec.add_zero _] at known
  have cell : readLE u.mem (s.regs 2 - word 24) 8 = s.regs 1 := by
    refine (spent.read ?_ ?_).trans known
    · have slot := inner.slot (off := 0) (k := 8) (show 0 + 8 ≤ 24 by decide)
      rwa [show (⟨s.regs 2 - word 24, D - 24, 24⟩ : StackArea).sp + word 0 =
        s.regs 2 - word 24 from BitVec.add_zero _] at slot
    refine fun r mem i hi => ?_
    obtain rfl := List.mem_singleton.mp mem
    have apart := inner.clear (off := 0) (k := 8) (l := 8) (n := 16) (.inr (by decide))
      (show 0 + 8 ≤ 24 by decide) (show 8 + 16 ≤ 24 by decide) i hi
    dsimp only at apart
    rwa [show s.regs 2 - word 24 + word 0 = s.regs 2 - word 24 from BitVec.add_zero _] at apart
  have after : GoFrame p H ⟨s.regs 2 - word 24, D - 24, 24⟩ (s.regs 27) I s.mem u.mem :=
    spent.frame inner fun x mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact inner.spare (l := 8) (n := 16) (show 8 + 16 ≤ 24 by decide) x mem
  refine RV64.Served.block (dispatchBack after check (back.1.trans t1) (back.2.1.trans ht.stack)
      (back.2.2.trans ht.thread) cell even)
    fun w ⟨wpc, w2, w27, w10, wm⟩ => .done ⟨⟨wpc, ?_, w27⟩, w10.trans bit, ?_, ?_⟩
  · exact w2.trans (BitVec.sub_add_cancel _ _)
  · have outer : GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem t.mem :=
      below.spent.frame frame fun _ _ => nofun
    have all := below.spent.trans (outer.rise (k := 24) (qs := []) (by dsimp only; omega) spent
      fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact .inl ⟨8, rfl, show 8 + 16 ≤ 24 by decide⟩)
    rwa [Nat.zero_add, ← wm] at all
  rw [wm]
  exact carries.trans (carries.effect below) kept

end BtcLean.Impl.ISA.RV64.SigCache
