import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.MultisigShape
import BtcLean.Impl.ISA.MultisigStock
import BtcLean.Impl.ISA.ScriptStackEngine
import BtcLean.Impl.ISA.X86.MultisigBetween
import BtcLean.Impl.ISA.X86.MultisigExtra
import BtcLean.Impl.ISA.X86.MultisigOpen
import BtcLean.Impl.ISA.X86.MultisigRange
import BtcLean.Impl.ISA.X86.MultisigRefused
import BtcLean.Impl.ISA.X86.MultisigTakeSigs
import BtcLean.Impl.ISA.X86.NumberPop

/-!
  # btcd's x86-64 opcodeCheckMultiSig finds a bad operand

  The opcode stops at the first number that is not allowed and at the first
  item that is missing. The loops before this step are in other modules.

  Checked claims:
  * The opcode returns an error if the number of keys is missing or not allowed.
  * It returns an error if a key, a signature or the extra item is missing.
  * It returns an error if the number of signatures is missing or not allowed.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Bad Call Item Stock)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend (ErrorAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Script (ScriptNum.read)
open BtcLean.Script.Interpreter (readNumber)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop}
  {sp ret keys sigs table : Word} {depth d i n off ops cost fee hashFee checkFee : Nat} {c : Call}
  {flags : Script.Flags} {start m : Memory} {recs : List Word} {front rest items : List Item}
  {l : Fields} {s u : State} {post : State → Prop}

/-- The main stack as an object of the stack methods. The set `I` has the inputs
of the script loop. -/
theorem Paused.stacked (h : Paused p H J sp depth c start start rest.length ops cost l m)
    (stock : Stock p H ⟨sp, depth, layout.top⟩ I J c start (front ++ rest))
    (write : Span p.writable c.vm 440) :
    StackStage p H layout (wide c) sp c.thread depth I start start (c.vm + 288) c.main c.rows l cost
      rest m := by
  have now := stock.now h.frame h.grown
  have stage := h.stage.widen (qs := wide c) fun r mem => List.mem_append_left _ mem
  refine ⟨⟨{ stage.kept with frame := now.frame }, stage.effect⟩,
    now.owned write le_rfl le_rfl, now.holds (stock.below h.frame h.items), fun r mem => ?_⟩
  simp only [ScriptStack.ranges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · rw [BitVec.add_assoc]
    exact .head _
  exact .tail _ (.tail _ (.head _))

/-- PopInt has returned an error or a number that is not allowed. -/
theorem popped_bad {good : Int → Prop} (bad : Bad good rest) {stk main : Word} {slots : Nat}
    {t : State} (h : PopOutcome stk main slots t rest) :
    t.regs 3 ≠ 0 ∨ t.regs 3 = 0 ∧
      ∃ n, t.regs 0 = BitVec.ofInt 64 n ∧ n.natAbs < 2 ^ 31 ∧ ¬good n := by
  rcases rest with _ | ⟨x, rest⟩
  · exact .inl h
  obtain ⟨h, -⟩ := h
  unfold Parsed at h
  cases eq : ScriptNum.read false 4 x.bytes with
  | none => rw [eq] at h; exact .inl h
  | some n =>
    rw [eq] at h
    have reads : readNumber x.bytes = .ok n := by rw [readNumber, eq]
    exact .inr ⟨h.2, n, h.1, Handler.read_small reads, bad n reads⟩

/-- The opcode calls PopInt on any stack. -/
theorem Paused.pops (h : Paused p H J sp depth c start start rest.length ops cost l m)
    (stock : Stock p H ⟨sp, depth, layout.top⟩ I J c start (front ++ rest))
    (write : Span p.writable c.vm 440) (clear : DisjointRead c.main (24 * c.rows) (c.vm + 376) 8)
    (code : PopCode p lib H d I start) (deep : 208 + d ≤ depth ∧ 272 ≤ depth)
    (at_ : Enters btcdAMD64StackPopIntBase ret sp c.thread m u) (canonical : ret.toNat < 2 ^ 47)
    (u0 : u.regs 0 = c.vm + 288) (avoid : Avoid l [(0, 8)] layout.top)
    (room : cost + H.charge 24 ≤ H.room start)
    (next : ∀ t, Runs ret sp c.thread t → PopOutcome (c.vm + 288) c.main c.rows t rest →
      Stage p H layout (wide c) sp c.thread depth I start start l (cost + H.charge 24) t.mem →
      readLE t.mem (c.vm + 376) 8 = word ops →
      GoOwned p H ⟨sp, depth, layout.top⟩ I (c.vm + 376) 8 t.mem → Served p lib post t) :
    Served p lib post u := by
  have b := h.stacked stock write
  have frame := b.stage.kept.frame
  have hidden := at_.hidden frame (by omega)
  have fits : 16 ≤ 8 + layout.top := by decide
  have ⟨owned, holds⟩ := b.object at_ (d := depth - 8) (top := 16) (by omega) fits
  have own : GoOwned p H ⟨sp, depth, layout.top⟩ I (c.vm + 376) 8 m :=
    have own := h.lent _ (.tail _ (.head _))
    { own with apart := fun x mem => own.apart x (stock.wide x mem) }
  have at312 : c.vm + 288 + 24 = c.vm + 312 := by rw [BitVec.add_assoc]; rfl
  have lax : Lax p I start (c.vm + 288) := by
    unfold Lax
    rw [at312]
    refine ⟨stock.stage.read.field 312 1 (by decide), ?_, stock.stage.header.2.2⟩
    have := stock.stage.fixed.2.field 8 1 (by decide)
    rwa [BitVec.add_assoc] at this
  have used := h.grown.room
  refine (PopNumber.pop_run (at_.enter frame code.pop (d := depth - 8) (by omega) fits canonical)
    code (by omega) u0 lax owned holds (fun x mem => ?_) (by
      have := hidden.grown.room
      omega)).bind fun t ⟨back, out, e⟩ => ?_
  · exact stock.loaded.2.2.2 x (List.mem_append_right _ mem)
  have ⟨total, stage⟩ := b.stage.visit (qs := ScriptStack.ranges (c.vm + 288) c.main c.rows) at_
    (by omega) e b.mine (fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact b.owned.count
      obtain rfl := List.mem_singleton.mp mem
      exact b.owned.array) avoid (by decide)
  refine next t (at_.back back) out stage ((total.read own.safe fun r one => ?_).trans h.count)
    (own.after total.grown)
  simp only [ScriptStack.ranges, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · rw [BitVec.add_assoc]
    exact Segwit.gap_disjoint (sp := c.vm) (b := 296) (k := 8) (c := 376) (n := 8) (by decide)
      (by decide) (by decide)
  · exact clear
  have := own.frame frame (off := 0) (l := 8) (by dsimp only; decide)
  simpa [word] using this

/-- The opcode goes to the code of an error and returns it. -/
theorem blames (b : Stage p H layout (wide c) sp c.thread depth I start start l cost s.mem)
    (link : (592, 8, c.back) ∈ l) (text : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (code : StackNeeds p lib H d I start) (canonical : c.back.toNat < 2 ^ 47)
    (deep : 208 + d ≤ depth) {f : Nat × Nat × Nat × Nat × Nat} (place : f ∈ faults)
    (run : Runs (here + word f.1) sp c.thread s) (room : cost + H.charge 24 ≤ H.room start) :
    Served p lib (Refused p H I sp depth c start (cost + H.charge 24)) s := by
  have user := code.slices.user
  have used := b.effect.grown.room
  refine .block (askFault (b.kept.forget (List.forall_mem_singleton.mpr link)) text user (by omega)
    place run) fun u ⟨m, k, enters, u0, u3⟩ => ?_
  have error : ErrorAt m (sp + word 560) (word f.2.1) (here + word f.2.2.1) (word f.2.2.2.1) := by
    refine ⟨k.holds (560, 8, word f.2.1) (by simp), ?_, ?_⟩
    · exact field_at sp 560 8 ▸ k.holds (568, 8, here + word f.2.2.1) (by simp)
    exact field_at sp 560 16 ▸ k.holds (576, 8, word f.2.2.2.1) (by simp)
  have site : (here + word f.2.2.2.2).toNat < 2 ^ 47 := by
    simp only [faults, List.mem_cons, List.not_mem_nil, or_false] at place
    rcases place with rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
  refine k.box code.boxes enters code.box (by omega) site code.type u0 u3 (by decide) (by decide)
    error (by omega) (of_decide_eq_true rfl) (by decide) fun w run k _ => ?_
  refine .block (leaveFault k (by simp) text user canonical place run)
    fun x ⟨⟨run, bad⟩, same⟩ => .done ?_
  refine ⟨run, bad, same ▸ ?_⟩
  exact ((b.turn k).forget fun _ no => by cases no).weaken (by omega)

/-- nipN finds no operand, and the opcode returns its error. -/
theorem Paused.lacks (h : Paused p H J sp depth c start start 0 ops cost l m)
    (stock : Stock p H ⟨sp, depth, layout.top⟩ I J c start items)
    (write : Span p.writable c.vm 440) (code : StackNeeds p lib H d I start)
    (text : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (canonical : c.back.toNat < 2 ^ 47)
    (deep : 208 + d ≤ depth ∧ 272 ≤ depth) (link : (592, 8, c.back) ∈ l)
    (place : off ∈ [709, 1387, 1691])
    (at_ : Enters btcdAMD64NipNBase (here + word off) sp c.thread m u)
    (u0 : u.regs 0 = c.vm + 288) (u3 : u.regs 3 = 0) (avoid : Avoid l [(0, 16)] layout.top)
    (room : cost + H.charge 24 ≤ H.room start) :
    Served p lib (Refused p H I sp depth c start (cost + H.charge 24)) u := by
  have b := h.stacked (front := items) (rest := []) (by rwa [List.append_nil]) write
  have site : (here + word off).toNat < 2 ^ 47 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at place
    rcases place with rfl | rfl | rfl <;> exact of_decide_eq_true rfl
  refine b.nip at_ code (by omega) site u0 (i := 0) (by rw [u3]; decide) room avoid (by decide)
    (fun t x ys eq _ _ _ => by simp [StackMoves.nip] at eq) fun t _ run fault b => ?_
  refine .block (leaveItem b.stage.kept link text code.slices.user canonical place run
    fault.ne_nil) fun v ⟨⟨run, bad⟩, same⟩ => .done ⟨run, bad, same ▸ ?_⟩
  exact b.stage.forget fun _ no => by cases no

/-- PopInt fails for the number of keys, or the number is out of range, or it is
too large for the number of operations. -/
theorem Paused.refuses
    (h : Paused p H J sp depth c start start items.length c.ops 0 [(592, 8, c.back)] s.mem)
    (stock : Stock p H ⟨sp, depth, layout.top⟩ I J c start items) (env : Base p J c start)
    (write : Span p.writable c.vm 440) (clear : DisjointRead c.main (24 * c.rows) (c.vm + 376) 8)
    (code : PopCode p lib H d I start) (text : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (canonical : c.back.toNat < 2 ^ 47) (deep : 208 + d ≤ depth ∧ 272 ≤ depth)
    (small : c.ops ≤ 201)
    (bad : Bad (fun n => 0 ≤ n ∧ n ≤ 20 ∧ c.ops + n ≤ 201) items)
    (run : Runs here (sp + word 592) c.thread s) (at_ : s.regs 6 = c.vm)
    (room : H.charge 24 + H.charge 24 ≤ H.room start) :
    Served p lib (Refused p H I sp depth c start (H.charge 24 + H.charge 24)) s := by
  have user := code.stack.slices.user
  have wideText : Linked p J start (here, btcdAMD64OpCheckMultiSig) :=
    ⟨text.1, text.2.1.mono stock.wide, text.2.2⟩
  refine .block (Multisig.begin h.stage.kept wideText user env (by omega) run at_)
    fun t ⟨m, k, enters, t0⟩ => ?_
  refine (h.turn k).pops (front := []) stock write clear code deep enters (of_decide_eq_true rfl) t0
    (of_decide_eq_true rfl) (by omega) fun u run popped b count own => ?_
  have k := b.kept
  rcases popped_bad bad popped with failed | ⟨fine, n, value, few, no⟩
  · refine .block (leaveNumber k (by simp) text user canonical (.head _) run failed)
      fun v ⟨⟨run, bad⟩, same⟩ => .done ⟨run, bad, same ▸ ?_⟩
    exact (b.forget fun _ no => by cases no).weaken (by omega)
  by_cases far : n < 0 ∨ 20 < n
  · refine .block (keysRange k text run value fine few far) fun v ⟨⟨f, place, run⟩, same⟩ => ?_
    exact (blames (same ▸ b) (by simp) text code.stack canonical deep.1 place run (by omega)).mono
      fun w done => done.weaken (by omega)
  obtain ⟨k', rfl⟩ : ∃ k' : Nat, n = k' := ⟨n.toNat, by omega⟩
  refine .block (keysAdmit k text run value fine (by omega)) fun v ⟨⟨run, v1⟩, same⟩ => ?_
  rw [← same] at b count own
  refine .block (opsRange (link := c.back) (b.forget (by simp)) text user own
    (.tail _ (.head _)) count run v1 (by omega) small (by omega)) fun w ⟨⟨f, place, run⟩, b⟩ => ?_
  exact (blames b (by simp) text code.stack canonical deep.1 place run (by omega)).mono
    fun x done => done.weaken (by omega)

/-- The stack has fewer items than keys. -/
theorem Taking.lacks (at_ : Taking p H J sp depth c start start table cost 0 i s)
    (stock : Stock p H ⟨sp, depth, layout.top⟩ I J c start items)
    (write : Span p.writable c.vm 440) (code : StackNeeds p lib H d I start)
    (text : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (canonical : c.back.toNat < 2 ^ 47)
    (deep : 208 + d ≤ depth ∧ 272 ≤ depth) (few : c.keys.length ≤ 20) (lt : i < c.keys.length)
    (room : cost + H.charge 24 ≤ H.room start) :
    Served p lib (Refused p H I sp depth c start (cost + H.charge 24)) s := by
  obtain ⟨run, regs, paused, -, -, -, -⟩ := at_
  refine .block (takeKey paused.begin ⟨text.1, text.2.1.mono stock.wide, text.2.2⟩
    code.slices.user (by omega) run regs lt (by omega)) fun t ⟨m, k, enters, t0, t3⟩ => ?_
  exact (paused.finish k).1.lacks (off := 709) stock write code text canonical deep (by simp)
    (by simp) enters t0 t3 (of_decide_eq_true rfl) room

/-- PopInt fails for the number of signatures, or the number is out of range. -/
theorem Taking.refuses (at_ : Taking p H J sp depth c start start table cost rest.length
      c.keys.length s)
    (stock : Stock p H ⟨sp, depth, layout.top⟩ I J c start (front ++ rest))
    (write : Span p.writable c.vm 440) (clear : DisjointRead c.main (24 * c.rows) (c.vm + 376) 8)
    (code : PopCode p lib H d I start) (text : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (canonical : c.back.toNat < 2 ^ 47) (deep : 208 + d ≤ depth ∧ 272 ≤ depth)
    (few : c.keys.length ≤ 20) (bad : Bad (fun n => 0 ≤ n ∧ n ≤ c.keys.length) rest)
    (room : cost + H.charge 24 + H.charge 24 ≤ H.room start) :
    Served p lib (Refused p H I sp depth c start (cost + H.charge 24 + H.charge 24)) s := by
  obtain ⟨run, regs, paused, -, -, -, -⟩ := at_
  have user := code.stack.slices.user
  refine .block (countAsk paused.begin ⟨text.1, text.2.1.mono stock.wide, text.2.2⟩ user
    (by omega) run regs) fun t ⟨m, k, enters, t0⟩ => ?_
  refine (paused.finish k).1.pops stock write clear code deep enters (of_decide_eq_true rfl) t0
    (of_decide_eq_true rfl) (by omega) fun u run popped b count own => ?_
  have k := b.kept
  rcases popped_bad bad popped with failed | ⟨fine, n, value, small, no⟩
  · refine .block (leaveNumber k (by simp) text user canonical (.tail _ (.head _)) run failed)
      fun v ⟨⟨run, bad⟩, same⟩ => .done ⟨run, bad, same ▸ ?_⟩
    exact (b.forget fun _ no => by cases no).weaken (by omega)
  refine .block (sigsRange (k.forget (by simp)) text user run value fine small few (by omega))
    fun v ⟨⟨f, place, run⟩, same⟩ => ?_
  exact blames (same ▸ b) (by simp) text code.stack canonical deep.1 place run (by omega)

/-- The stack has fewer items than signatures. -/
theorem Filing.lacks (at_ : Filing p H J sp depth c flags start start keys sigs cost 0 recs s)
    (stock : Stock p H ⟨sp, depth, layout.top⟩ I J c start items)
    (write : Span p.writable c.vm 440) (code : StackNeeds p lib H d I start)
    (text : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (canonical : c.back.toNat < 2 ^ 47)
    (deep : 208 + d ≤ depth ∧ 272 ≤ depth) (few : c.sigs.length ≤ 20)
    (lt : recs.length < c.sigs.length)
    (room : cost + recs.length * H.charge 32 + H.charge 24 ≤ H.room start) :
    Served p lib (Refused p H I sp depth c start (cost + recs.length * H.charge 32 + H.charge 24))
      s := by
  obtain ⟨run, regs, paused, -, -, -⟩ := at_
  refine .block (takeSig paused.begin ⟨text.1, text.2.1.mono stock.wide, text.2.2⟩
    code.slices.user (by omega) run regs lt (by omega)) fun t ⟨m, k, enters, t0, t3⟩ => ?_
  exact (paused.finish k).1.lacks (off := 1387) stock write code text canonical deep (by simp)
    (by simp) enters t0 t3 (of_decide_eq_true rfl) room

/-- The stack has no extra item. -/
theorem Filing.bare (at_ : Filing p H J sp depth c flags start start keys sigs cost 0 recs s)
    (stock : Stock p H ⟨sp, depth, layout.top⟩ I J c start items)
    (write : Span p.writable c.vm 440) (code : StackNeeds p lib H d I start)
    (text : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (canonical : c.back.toNat < 2 ^ 47)
    (deep : 208 + d ≤ depth ∧ 272 ≤ depth) (all : recs.length = c.sigs.length)
    (room : cost + recs.length * H.charge 32 + H.charge 24 ≤ H.room start) :
    Served p lib (Refused p H I sp depth c start (cost + recs.length * H.charge 32 + H.charge 24))
      s := by
  obtain ⟨run, regs, paused, -, -, -⟩ := at_
  rw [all] at regs
  refine .block (askDummy paused.begin ⟨text.1, text.2.1.mono stock.wide, text.2.2⟩
    code.slices.user (by omega) run regs) fun t ⟨m, k, enters, t0, t3⟩ => ?_
  exact (paused.finish k).1.lacks (off := 1691) stock write code text canonical deep (by simp)
    (by simp) enters t0 t3 (of_decide_eq_true rfl) room

end BtcLean.Impl.ISA.X86.Multisig
