import BtcLean.Impl.ISA.LoopNumberRule
import BtcLean.Impl.ISA.LoopSize
import BtcLean.Impl.ISA.X86.LoopPush
import BtcLean.Impl.ISA.X86.LoopSites
import BtcLean.Impl.ISA.X86.NumberPush
import BtcLean.Impl.ISA.X86.StackEntry

/-!
  # The opcodes that push a number, on x86-64

  For OP_1NEGATE, OP_1 to OP_16 and OP_DEPTH the dispatcher calls PushInt and
  returns nil.

  Checked claims:
  * PushInt, called for an opcode that pushes this number, does what the Script
    rule says.
  * The dispatcher does what the Script rule says for these 18 opcodes. The
    premises about btcd are the linked code, the opcode table and the contract
    of the allocator.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Handler (Answer Items ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (Context Opcode)
open BtcLean.Script.ScriptNum (encode)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {op : UInt8} {v : Visit} {s : State} {off back d : Nat}
  {n : Int} {items : List Item} {I : Word → Prop}

/-- The arguments of PushInt: the main stack and a number. -/
def numberArgs (n : Int) : Args := fun vm _ _ r => r 0 = vm + 288#64 ∧ r 3 = BitVec.ofInt 64 n

/-- The dispatcher has called PushInt with the number `n`. The call returns to `back`. -/
def CallsNumber (j : Job) (v : Visit) (back : Nat) (n : Int) (s t : State) : Prop :=
  Enters btcdAMD64PushIntBase (btcdAMD64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g
    s.mem t ∧ numberArgs n j.pl.vm 0 v.data t.regs

private theorem count_place (vm : Word) : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _

/-- A new item on the main stack is an answer of the rule. -/
theorem _root_.BtcLean.Impl.ISA.X86.PushOutcome.answer {m heap : Memory} {bytes : List UInt8}
    {k cost : Nat} (g : Given j v m) (st : Items (ground j v m) items m)
    (h : PushOutcome j.p j.H (j.pl.vm + 288) j.pl.main j.pl.rows items bytes m heap)
    (spent : GoSpent j.H v.a.sp (ranges (j.pl.vm + 288) j.pl.main j.pl.rows ++ [(v.a.sp + 8, k)])
      cost m heap) (fits : k ≤ 40) :
    Answer (ground j v m) m (.ok (bytes :: items.map Item.bytes)) 0 heap := by
  obtain ⟨x, rfl, ⟨J, new, at_⟩, holds⟩ := h
  have top := g.area.2
  have same : ∀ y, v.I y → heap y = m y := g.stage.still (o := 8) (n := k) (cost := cost)
    (spent.wider (fun r mem => by
      rw [ranges, count_place] at mem
      simp only [Handler.spots, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at mem ⊢
      tauto) le_rfl) (by omega)
  refine ⟨rfl, J, x :: items, new, rfl, holds.stacked
    (count_place _).symm fun y mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact item_kept at_ fun _ mine => ⟨.inr mine, rfl⟩
  exact item_kept (st.2.2.2 y mem) fun y mine => ⟨.inl mine, same y mine⟩

/-- PushInt does what the rule of an opcode that pushes this number says. -/
theorem number_runs (e : Entered j v btcdAMD64PushIntBase (numberArgs n) s)
    (code : PushCode j.p lib j.H d v.I s.mem) (deep : 120 + d ≤ j.need)
    (fee : j.H.charge 9 ≤ j.fee) (small : n.natAbs < 2 ^ 63)
    (rule : Pushes j.ctx v.op v.st.stack n) (one : adds v.op = 1) :
    Served j.p lib (fun t => Back s t ∧
      After j v s.mem (opcodeRule j.ctx v.op v.data.bytes v.next v.st) 0 t.mem) s := by
  obtain ⟨items, o⟩ := e.opened (n := 16) code.push (by decide)
  obtain ⟨rule, same, value⟩ := rule
  refine (NumberPush.push_run o.enter code deep e.args.1 e.args.2 small o.owned o.holds
    (by have := o.few; omega) (fee.trans o.room)).mono fun t ⟨back, push, effect⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at effect
  refine same.after e.given ?_
  rw [value, o.bytes]
  exact e.given.answered (push.answer e.given o.stack effect.spent (by decide)) (by decide) fee
    effect.spent

/-- The three places where the dispatcher clears the result after PushInt. -/
theorem clears {p : RV64.Permissions} {I : Word → Prop} {sp g : Word}
    (last : back ∈ [453, 485, 1212])
    (run : Runs (btcdAMD64DispatchOpcodeBase + word back) sp g s)
    (code : Linked p I s.mem (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode)) :
    CheckedArrives p s (NilAt (back + 4) sp g s.mem) := by
  have ex := code.1
  have text := code.2.2
  dsimp only at text ex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at last
  rcases last with rfl | rfl | rfl <;> refine from_pc run.pc ?_
  · x86_block text 457
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
      rfl⟩
  · x86_block text 489
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
      rfl⟩
  · x86_block text 1216
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
      rfl⟩

/-- The return addresses of PushInt, and the places where the dispatcher returns after them. -/
theorem number_sites : ∀ back ∈ [453, 485, 1212],
    (btcdAMD64DispatchOpcodeBase + word back).toNat < 2 ^ 47 ∧ Resumes (back + 4) 0 := by
  decide +kernel

/-- A block that calls PushInt and returns nil. -/
theorem number_block (code : ∀ I m, j.extra I m → PushCode j.p lib j.H d I m)
    (known : ∀ I m, j.extra I m → Dispatches j.p I m) (deep : 120 + d ≤ j.need)
    (fee : j.H.charge 9 ≤ j.fee) (small : n.natAbs < 2 ^ 63)
    (rule : Pushes j.ctx v.op v.st.stack n) (one : adds v.op = 1) (h : AtBlock (j.under 8) v off s)
    (last : back ∈ [453, 485, 1212]) (go : CheckedArrives j.p s (CallsNumber j v back n s)) :
    Served j.p lib (AtLeave (j.under 8) v s) s := by
  have given : Given (j.under 112) v s.mem := h.given
  have site : (btcdAMD64DispatchOpcodeBase + word back).toNat < 2 ^ 47 ∧ Resumes (back + 4) 0 :=
    number_sites _ last
  refine .block go fun t ⟨enters, pass⟩ => ?_
  have served := call_here (lib := lib) (j := j)
    (args := numberArgs n) (err := fun _ => 0) given h.user enters site.1 pass
    fun entered => number_runs entered (code _ _ entered.given.extra) deep fee small rule one
  refine served.bind fun u ⟨runs, done⟩ => ?_
  have later := kept_code (k := 112) known given done
  exact Served.block (clears last runs later.code) fun w at_ =>
    .done ⟨back + 4, 0, site.2, at_.1, by rw [at_.2.1, at_.2.2]; exact done⟩

private theorem numbers : ∀ i : Fin 16, leaf (UInt8.ofNat (81 + i)) = 463 := by decide +kernel

/-- The state after the CALL of PushInt. -/
private theorem reaches {r : Nat → Word} {f : Flags} {m heap : Memory} {sp g fs self : Word}
    (run : Runs (btcdAMD64DispatchOpcodeBase + word off) sp g s) (r4 : r 4 = s.regs 4 - 8)
    (rest : r 14 = s.regs 14 ∧ r 46 = s.regs 46 ∧ r 47 = s.regs 47)
    (mem : heap = storeLE 8 m (s.regs 4 - 8) (btcdAMD64DispatchOpcodeBase + word back))
    (args : r 0 = self + 288#64 ∧ r 3 = BitVec.ofInt 64 n) :
    Enters btcdAMD64PushIntBase (btcdAMD64DispatchOpcodeBase + word back) sp g m
        ⟨btcdAMD64PushIntBase, r, f, heap, fs⟩ ∧ numberArgs n self 0 v.data r := by
  rw [run.stack] at r4 mem
  exact ⟨⟨⟨rfl, r4, rest.1.trans run.thread, rest.2.1.trans run.low, rest.2.2.trans run.high⟩,
    mem⟩, args⟩

/-- The block of OP_1NEGATE calls PushInt with -1. -/
theorem negative_go (op : v.op = 79) (h : AtSpot (j.under 8) v 432 s)
    (code : Linked j.p I s.mem (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode)) :
    leaf v.op = 432 ∧ CheckedArrives j.p s (CallsNumber j v 453 (-1) s) := by
  refine ⟨op ▸ by decide +kernel, ?_⟩
  have vm : s.regs 0 = j.pl.vm := h.args.1
  have eng : UserSpan j.p.readable (s.regs 0) 1 := h.engine
  have link := h.link
  rw [← h.run.stack] at link
  have text := code.2.2
  have ex := code.1
  dsimp only at text ex
  refine from_pc h.run.pc ?_
  x86_block text
  refine ⟨by simpa using eng, link, ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, reaches h.run rfl ⟨rfl, rfl, rfl⟩ rfl
    ⟨congrArg (· + 288) vm, rfl⟩⟩

/-- The dispatcher pushes the number for OP_1NEGATE. -/
theorem dispatch_negative (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → PushCode j.p lib j.H d I m)
    (deep : 120 + d ≤ j.need) (fee : j.H.charge 9 ≤ j.fee) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs 79 := by
  refine dispatch_inline (j := j.under 8) known (off := 432) (by decide +kernel) fun v s op h => ?_
  exact number_block (j := j) (n := -1) (back := 453) code known deep fee (by decide)
    (pushes_number _ _ (by rw [op]; decide)) (op ▸ by decide) h (by decide)
    (negative_go op h.toAtSpot (known _ _ h.given.extra).code).2

private theorem small_value : ∀ i : Fin 16,
    (((((0 + (wide (UInt8.ofNat (81 + i)) + (0 + -80)) : Word).truncate 32).zeroExtend 64 :
      Word).truncate (8 * 1)).zeroExtend 64 : Word) =
        BitVec.ofInt 64 ((81 + i.val : Nat) - 0x50 : Int) := by
  decide +kernel

/-- The block of OP_1 to OP_16 calls PushInt with the number of the opcode. -/
theorem small_go (low : 81 ≤ v.op.toNat) (high : v.op.toNat ≤ 96)
    (code : Linked j.p I s.mem (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode)) :
    leaf v.op = 463 ∧ (AtSpot (j.under 8) v 463 s →
      CheckedArrives j.p s (CallsNumber j v 485 ((v.op.toNat : Int) - 0x50) s)) := by
  have at_ := numbers ⟨v.op.toNat - 81, by omega⟩
  have value := small_value ⟨v.op.toNat - 81, by omega⟩
  simp only [show 81 + (v.op.toNat - 81) = v.op.toNat by omega, UInt8.ofNat_toNat] at at_ value
  refine ⟨at_, fun h => ?_⟩
  have vm : s.regs 0 = j.pl.vm := h.args.1
  have byte := h.byte
  have eng : UserSpan j.p.readable (s.regs 0) 1 := h.engine
  have link := h.link
  rw [← h.run.stack] at link
  have text := code.2.2
  have ex := code.1
  dsimp only at text ex
  refine from_pc h.run.pc ?_
  x86_block text
  refine ⟨by simpa using eng, link, ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, reaches h.run rfl ⟨rfl, rfl, rfl⟩ rfl
    ⟨congrArg (· + 288) vm, by rw [← byte] at value; exact value⟩⟩

/-- The dispatcher pushes the number for OP_1 to OP_16. -/
theorem dispatch_small (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → PushCode j.p lib j.H d I m)
    (deep : 120 + d ≤ j.need) (fee : j.H.charge 9 ≤ j.fee) (low : 81 ≤ op.toNat)
    (high : op.toNat ≤ 96) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  have at_ := numbers ⟨op.toNat - 81, by omega⟩
  simp only [show 81 + (op.toNat - 81) = op.toNat by omega, UInt8.ofNat_toNat] at at_
  refine dispatch_inline (j := j.under 8) known at_ fun v s op h => ?_
  subst op
  refine number_block (j := j) (n := (v.op.toNat : Int) - 0x50) (back := 485) code known deep fee
    (by omega) (pushes_number _ _ ?_) (adds_push high fun eq => by
      rw [eq] at low
      exact absurd low (by decide)) h (by decide)
    ((small_go low high (known _ _ h.given.extra).code).2 h.toAtSpot)
  simp only [Opcode.ofByte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

private theorem low_half (m : Memory) (a : Word) :
    (readLE m a 4).truncate 32 = (readLE m a 8).truncate 32 := by
  simp only [readLE]
  bv_decide

private theorem depth_place (a : Word) : 0 + (0 + (a + (0 + (296 + (0 + 0))))) = a + 296 := by
  simp only [zero_add_word, add_zero_word]

private theorem low_count_word {m : Memory} {a : Word} {k : Nat} (few : k < 2 ^ 31)
    (count : readLE m (a + 296) 8 = word k) :
    ((readLE m (0 + (0 + (a + (0 + (296 + (0 + 0)))))) 4).truncate 32).signExtend 64 = word k := by
  rw [depth_place, low_half, count]
  exact sign_word (by omega)

/-- The block of OP_DEPTH calls PushInt with the number of the items. -/
theorem depth_go (op : v.op = 116) (h : AtSpot (j.under 8) v 1185 s)
    (code : Linked j.p I s.mem (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode)) :
    v.st.stack.length < 2 ^ 31 ∧ leaf v.op = 1185 ∧
      CheckedArrives j.p s (CallsNumber j v 1212 v.st.stack.length s) := by
  obtain ⟨items, eq, stack⟩ := h.poised.holds.stack
  have few : v.st.stack.length < 2 ^ 31 := by
    have one : items.length ≤ j.pl.rows := stack.2.1
    have two : j.pl.rows < 2 ^ 31 := h.poised.holds.engine.short
    rw [eq, List.length_map]
    omega
  refine ⟨few, op ▸ by decide +kernel, ?_⟩
  have vm : s.regs 0 = j.pl.vm := h.args.1
  have eng : UserSpan j.p.readable (s.regs 0) 1 := h.engine
  have link := h.link
  rw [← h.run.stack] at link
  have count := low_count_word few (m := s.mem) (a := s.regs 0) (by
    rw [vm, eq, List.length_map]
    exact stack.1)
  have read : UserSpan j.p.readable (0 + (0 + (s.regs 0 + (0 + (296 + (0 + 0)))))) 4 := by
    rw [depth_place, vm]
    exact h.user.read (h.poised.holds.engine.read.field 296 4 (by decide))
  have text := code.2.2
  have ex := code.1
  dsimp only at text ex
  refine from_pc h.run.pc ?_
  x86_block text
  refine ⟨by simpa using eng, read, link, ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, reaches h.run rfl ⟨rfl, rfl, rfl⟩ rfl
    ⟨(BitVec.zero_add _).trans (congrArg (· + 288) vm), count⟩⟩

/-- The dispatcher pushes the number of the items for OP_DEPTH. -/
theorem dispatch_depth (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → PushCode j.p lib j.H d I m)
    (deep : 120 + d ≤ j.need) (fee : j.H.charge 9 ≤ j.fee) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs 116 := by
  refine dispatch_inline (j := j.under 8) known (off := 1185) (by decide +kernel) fun v s op h => ?_
  have ⟨few, _, go⟩ := depth_go op h.toAtSpot (known _ _ h.given.extra).code
  exact number_block (j := j) (n := v.st.stack.length) (back := 1212) code known deep fee
    (by omega) (op ▸ pushes_depth _ _) (op ▸ by decide) h (by decide) go

end BtcLean.Impl.ISA.X86.Loop
