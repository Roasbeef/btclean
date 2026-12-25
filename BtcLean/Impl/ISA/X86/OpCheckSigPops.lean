import BtcLean.Impl.ISA.X86.OpCheckSigItems
import BtcLean.Impl.ISA.X86.OpCheckSigStart
import BtcLean.Impl.ISA.X86.PopRun

/-!
  # The two pops of btcd's CHECKSIG opcode on x86-64

  The opcode starts with the removal of the key and of the signature.

  Checked claims:
  * Every run from the entry with at least two items reaches the end of the
    second pop. The opcode then has both slice headers, and the stack is two
    items shorter.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link main : Word}
  {depth n cap : Nat} {I : Word → Prop} {start first : Memory} {s : State} {q : Args}
  {sig key : List UInt8} {rs : List (Word × Nat)}

/-- The opcode asks for the top item. -/
theorem enter (h : Kept p H layout sp g depth I start first [(1056, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 1056) g s) (at_ : s.regs 6 = q.vm)
    (engine : UserSpan p.readable q.vm 1) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        [(712, 8, q.vm + 288), (1096, 8, q.vm), (1056, 8, link)] 0 m ∧
      Enters btcdAMD64NipNBase (here + 61) sp g m u ∧ u.regs 0 = q.vm + 288 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 1056 1048 928 [(1056, 8, link)]
  simp only [at_]
  go_put user code k text 1096 8 (q.vm) rfl
  go_step text run [at_]
  refine ⟨engine, ?_⟩
  go_put user code k text 712 8 (q.vm + 288) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The opcode saves the key slice and asks for the next item. -/
theorem next (h : Kept p H layout sp g depth I start first
      [(712, 8, q.vm + 288), (1096, 8, q.vm), (1056, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 61) sp g s) (r0 : s.regs 0 = q.key)
    (r3 : s.regs 3 = word key.length) (r1 : s.regs 1 = q.keyCap) (r7 : s.regs 7 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (popped q link key) 0 m ∧
      Enters btcdAMD64NipNBase (here + 113) sp g m u ∧ u.regs 0 = q.vm + 288 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r7]
  rw [ite_eq_right (by decide)]
  go_step text run [r1]
  go_put user code k text 392 8 (q.keyCap) rfl
  go_step text run [r3]
  go_put user code k text 360 8 (word key.length) rfl
  go_step text run [r0]
  go_put user code k text 416 8 (q.key) rfl
  go_step text run [known% k 712 8 (q.vm + 288)]
  have known := k.get user 712 8 (by decide)
  go_forget k (popped q link key)
  exact ⟨known, k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- One pop from its call to its return. -/
private theorem removed {l : Fields} {m : Memory} {u : State} {ret vm ptr len room : Word} {j : Nat}
    (b : Stage p H layout rs sp g depth I start first l 0 m) (mine : (vm + 296, 8) ∈ rs)
    (at_ : Enters btcdAMD64NipNBase ret sp g m u) (canonical : ret.toNat < 2 ^ 47)
    (nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN)) (user : Canonical p)
    (deep : 144 ≤ depth) (u0 : u.regs 0 = vm + 288) (u3 : u.regs 3 = 0)
    (items : Items p H ⟨sp, depth, layout.top⟩ I m vm main n cap) (small : j + 1 < 2 ^ 31)
    (size : readLE m (vm + 296) 8 = word (j + 1))
    (slot : Source p H ⟨sp, depth, layout.top⟩ m (main + word (24 * j)) 24)
    (item : SliceAt m (main + word (24 * j)) ptr len room) (avoid : Avoid l [(0, 16)] layout.top) :
    CheckedArrives p u fun t => (Runs ret sp g t ∧ t.regs 0 = ptr ∧ t.regs 3 = len ∧
        t.regs 1 = room ∧ t.regs 7 = 0) ∧
      GoEffect p writerAssert H sp ([(vm + 296, 8)] ++ [(sp, 16)]) 0 m t.mem ∧
      Stage p H layout rs sp g depth I start first l 0 t.mem ∧
      Items p H ⟨sp, depth, layout.top⟩ I t.mem vm main n cap ∧
      readLE t.mem (vm + 296) 8 = word j := by
  have some' : 8 ≤ depth := by omega
  have inner : 8 + 136 ≤ depth := by omega
  have fits : 24 ≤ 8 + layout.top := by decide
  have up : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have k := b.kept.entered at_ some'
  have still {a : Word} {c : Nat} (source : Source p H ⟨sp, depth, layout.top⟩ m a c) :
      readLE u.mem a c = readLE m a c := k.word source
  have part (off : Nat) (le : off + 8 ≤ 24) := k.load slot off 8 le
  refine arrives_mono (Pop.pop_run (n := j) (ptr := ptr) (len := len) (cap := room)
    (at_.enter b.kept.frame nip inner fits canonical) nip user le_rfl u0 u3
    (b.kept.passes at_ inner fits items.table.1) ((still items.table.1).trans items.table.2)
    (by rw [up]; exact at_.owned b.kept.frame inner fits items.count)
    (by rw [up]; exact (still (.owned items.count)).trans size) small
    (b.kept.passes at_ inner fits slot)
    ⟨(part 0 (by decide)).trans item.1, (part 8 (by decide)).trans item.2.1,
      (part 16 (by decide)).trans item.2.2⟩) fun t ⟨back, t0, t3, t1, t7, value, effect⟩ => ?_
  rw [up] at value effect
  have ⟨e, b⟩ := b.visit (qs := [(vm + 296, 8)]) at_ some' effect
    (fun q mem => by rwa [List.mem_singleton.mp mem])
    (fun q mem => by obtain rfl := List.mem_singleton.mp mem; exact items.count) avoid (by decide)
  have frame := k.frame
  have clear (off : Word) (gap : ∀ i : Fin 8, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
      (source : Source p H ⟨sp, depth, layout.top⟩ m (vm + off) 8) :
      Clear ([(vm + 296, 8)] ++ [(sp, 16)]) (vm + off) 8 := fun r mem => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact DisjointRead.atOffsets vm gap
    simpa [word] using frame.held.apart (off := 0) source.2.2 (show 0 + 16 ≤ layout.top by decide)
  exact ⟨⟨at_.back back, t0, t3, t1, t7⟩, e, b,
    items.after e (clear 288 (by decide) items.table.1) (clear 304 (by decide) items.limit.1),
    value⟩

/-- The opcode removes the key and the signature. -/
theorem pops (b : Stage p H layout rs sp g depth I start first [(1056, 8, link)] 0 s.mem)
    (mine : (q.vm + 296, 8) ∈ rs) (code : Linked p I start (here, btcdAMD64OpcodeCheckSig))
    (nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN)) (user : Canonical p)
    (deep : 144 ≤ depth) (run : Runs here (sp + word 1056) g s) (at_ : s.regs 6 = q.vm)
    (engine : UserSpan p.readable q.vm 1)
    (items : Items p H ⟨sp, depth, layout.top⟩ I s.mem q.vm main n cap) (more : n + 1 < cap)
    (size : readLE s.mem (q.vm + 296) 8 = word (n + 2))
    (upper : Source p H ⟨sp, depth, layout.top⟩ s.mem (main + word (24 * (n + 1))) 24)
    (keyAt : SliceAt s.mem (main + word (24 * (n + 1))) q.key (word key.length) q.keyCap)
    (sigAt : SliceAt s.mem (main + word (24 * n)) q.sig (word sig.length) q.sigCap) :
    CheckedArrives p s fun u => Entry sp g q sig u ∧
      Stage p H layout rs sp g depth I start first (popped q link key) 0 u.mem ∧
      Items p H ⟨sp, depth, layout.top⟩ I u.mem q.vm main n cap ∧
      readLE u.mem (q.vm + 296) 8 = word n := by
  have some' : 8 ≤ depth := by omega
  have small := items.small
  refine arrives_bind (enter b.kept code user some' run at_ engine) fun t ⟨m, k, at1, t0, t3⟩ => ?_
  have b := b.turn k
  obtain ⟨items', size'⟩ := items.kept k
  have at_slot {m heap : Memory} {l : Fields} {j : Nat} {x y z : Word}
      (k : Kept p H layout sp g depth I start m l 0 heap)
      (h : Source p H ⟨sp, depth, layout.top⟩ m (main + word (24 * j)) 24 ∧
        SliceAt m (main + word (24 * j)) x y z) :
      Source p H ⟨sp, depth, layout.top⟩ heap (main + word (24 * j)) 24 ∧
        SliceAt heap (main + word (24 * j)) x y z :=
    ⟨k.source h.1, (k.load h.1 0 8 (by decide)).trans h.2.1,
      (k.load h.1 8 8 (by decide)).trans h.2.2.1, (k.load h.1 16 8 (by decide)).trans h.2.2.2⟩
  have top := at_slot k ⟨upper, keyAt⟩
  have low := at_slot k ⟨.owned items.slot, sigAt⟩
  refine arrives_bind (removed b mine at1 (by decide) nip user deep t0 t3 items' (j := n + 1)
    (by omega) (size'.trans size) top.1 top.2 (of_decide_eq_true rfl))
    fun u ⟨⟨run, u0, u3, u1, u7⟩, e, b, items', size'⟩ => ?_
  have left : Clear ([(q.vm + 296, 8)] ++ [(sp, 16)]) (main + word (24 * n)) 24 := fun r mem => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact items.apart
    simpa [word] using b.kept.frame.held.apart (off := 0) low.1.2.2
      (show 0 + 16 ≤ layout.top by decide)
  have part (off : Nat) (le : off + 8 ≤ 24) :=
    e.read (low.1.2.1.field off 8 le) (left.field off 8 le)
  have low := show Source p H ⟨sp, depth, layout.top⟩ u.mem (main + word (24 * n)) 24 ∧
      SliceAt u.mem (main + word (24 * n)) q.sig (word sig.length) q.sigCap from
    ⟨.owned items'.slot, (part 0 (by decide)).trans low.2.1,
      (part 8 (by decide)).trans low.2.2.1, (part 16 (by decide)).trans low.2.2.2⟩
  refine arrives_bind (next b.kept code user some' run u0 u3 u1 u7)
    fun v ⟨m, k, at2, v0, v3⟩ => ?_
  have b := b.turn k
  obtain ⟨items', size⟩ := items'.kept k
  have low := at_slot k low
  refine arrives_mono (removed b mine at2 (by decide) nip user deep v0 v3 items' (j := n)
    (by omega) (size.trans size') low.1 low.2 (of_decide_eq_true rfl))
    fun w ⟨⟨run, w0, w3, w1, w7⟩, _, b, items', size'⟩ =>
      ⟨⟨run, ⟨w0, w3, w1⟩, w7⟩, b, items', size'⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
