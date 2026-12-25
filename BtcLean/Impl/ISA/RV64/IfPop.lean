import BtcLean.Impl.ISA.RV64.IfPopCode

/-!
  # btcd's popIfBool on RV64

  OP_IF and OP_NOTIF take their argument off the main stack with popIfBool. The
  engine marks a tapscript with its witness program and the version 1.

  Checked claims:
  * On a stack with an item, popIfBool returns the value of the Script rule and
    leaves the other items.
  * It returns an error on an empty stack and, in a tapscript, for every
    argument that is not empty and not the byte 1.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

/-- What popIfBool needs besides the stack. -/
structure IfCode (G : Ground) (lib : Library) : Prop where
  /-- popIfBool. -/
  text : Linked G.p G.I G.start (btcdRV64PopIfBoolBase, btcdRV64PopIfBool)
  /-- PopBool and nipN. -/
  bool : BoolCode G lib
  /-- The conversion of an error. -/
  box : BoxCode G lib

/-- How the engine tells popIfBool whether the argument must be minimal. -/
def Marks (vm : Word) (heap : Memory) : Bool → Prop
  | true => readLE heap (vm + 392) 8 ≠ 0 ∧ readLE heap (vm + 384) 8 = 1
  | false => readLE heap vm 4 &&& 16384 = 0 ∧
      (readLE heap (vm + 392) 8 = 0 ∨ readLE heap (vm + 384) 8 = 0)

/-- An argument that a tapscript rejects. -/
def Wide (strict : Bool) (bytes : List UInt8) : Prop :=
  strict = true ∧ bytes ≠ [] ∧ bytes ≠ [1]

/-- What popIfBool returns: the value of the top item, or an error. The other
items stay on the stack. -/
def Chosen (G : Ground) (strict : Bool) (items : List Item) (value err : Word) (heap : Memory) :
    Prop :=
  match items with
  | [] => err ≠ 0
  | x :: rest => (Wide strict x.bytes ∧ err ≠ 0) ∨
      (¬Wide strict x.bytes ∧ value = (if castToBool x.bytes then 1 else 0) ∧ err = 0 ∧
        Items G rest heap)

variable {G : Ground} {lib : Library} {out : State → Prop} {s : State} {items : List Item}
  {d : Nat} {strict : Bool}

open IfPop BoolPop

/-- popIfBool takes the argument of a conditional off the main stack. -/
theorem popIfBool (code : IfCode G lib) (c : Calls G d btcdRV64PopIfBoolBase s) (deep : 208 ≤ d)
    (st : Items G items s.mem) (few : items.length ≤ 1000) (self : s.regs 10 = G.vm)
    (mode : ∀ heap, GoSpent G.H (s.regs 2) [] 0 s.mem heap → Marks G.vm heap strict)
    (room : G.H.charge 24 ≤ G.H.room s.mem)
    (k : ∀ t, Back s t → GoSpent G.H (s.regs 2) [(G.vm + 296, 8)] (G.H.charge 24) s.mem t.mem →
      Chosen G strict items (t.regs 10) (t.regs 11) t.mem → Served G.p lib out t) :
    Served G.p lib out s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e st self mode room k
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 48 := ⟨r 2 - word 48, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e mode
  replace k : ∀ t : State, t.pc = r 1 &&& ~~~1 → t.regs 2 = f + word 48 → t.regs 27 = G.g →
      GoSpent G.H (f + word 48) [(G.vm + 296, 8)] (G.H.charge 24) m t.mem →
      Chosen G strict items (t.regs 10) (t.regs 11) t.mem → Served G.p lib out t :=
    fun t pc sp g spent value => k t ⟨pc.trans even, sp.trans eq.symm, g.trans thread.symm⟩
      (by rw [eq]; exact spent) value
  obtain ⟨read, write, align⟩ := e.under (by omega) rfl
  obtain ⟨guard, bound⟩ := e.guard (by dsimp only; omega)
  have write' : Span G.p.writable f 48 := by simpa using write.field 0 48 (by decide)
  refine .block (opened (code.text.now e.frame) code.text.1 eq (by rw [thread]; exact guard)
    (by rw [thread]; exact bound) write' align) fun ⟨_, r0, m0⟩ ⟨pc0, sp0, g0, self0, mem0⟩ => ?_
  dsimp only at pc0 sp0 g0 self0 mem0
  subst pc0
  have b0 (rs) (only : ∀ r ∈ rs, r ∈ home G) : Body G f 160 48 0 rs m 0 [(0, r 1)] m0 := by
    rw [mem0]
    exact Body.enter (st := [(0, 8, r 1), (0, 8, r 1)]) e (by decide) (by omega) rfl only rfl rfl
  have marks := mode m0 (spent_drop (b0 [] (by simp)).spent le_rfl)
  replace b0 := b0 [(G.vm + 296, 8)] (by simp [home])
  have st0 : Items G items m0 := by
    rw [mem0]
    exact Body.enter_items (args := 0) (st := [(0, 8, r 1), (0, 8, r 1)]) e (by decide) (by omega)
      rfl rfl st
  have enter0 : Stage G ⟨f, 160, 48⟩ m0 := b0.stage.enter le_rfl (by dsimp only; omega)
  have load : DataAccess G.p.readable f 8 := by
    simpa [word] using b0.stage.frame.load (off := 0) (by dsimp only; omega) rfl
  have pay := b0.spent.grown.room
  have lined := e.lined.1
  cases strict with
  | false =>
    refine .block (asksBool (code.text.now b0.stage.frame) code.text.1 (self0.trans self) e.read
      lined marks.1 marks.2) fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, self1, mem1⟩ => ?_
    dsimp only at pc1 link1 sp1 g1 self1 mem1
    subst pc1 mem1
    have calls : Calls G 160 btcdRV64PopBoolBase ⟨btcdRV64PopBoolBase, r1, m1⟩ :=
      ⟨rfl, by dsimp only; rw [link1]; decide, g1.trans (g0.trans thread), by
        dsimp only; rw [sp1, sp0]; exact enter0⟩
    refine popBool code.bool calls le_rfl st0 few self1 (by dsimp only; omega)
      fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ spent tested => ?_
    dsimp only at pc2 sp2 g2 spent tested
    rw [link1] at pc2
    subst pc2
    rw [sp1, sp0] at spent
    have b1 := b0.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl) rfl (by decide)
      (by decide)
    have fr1 := b1.stage.frame
    have back := b1.words.get (off := 0) rfl
    rw [show f + word 0 = f from BitVec.add_zero _] at back
    refine .block (hands (code.text.now fr1) code.text.1 (sp2.trans (sp1.trans sp0)) back load)
      fun t ⟨pc, sp, g, ten, err, mem⟩ =>
        k t pc sp (g.trans (g2.trans (g1.trans (g0.trans thread)))) ?_ ?_
    · rw [mem]
      exact spent_drop b1.spent (by omega)
    rw [ten, err, mem]
    cases items with
    | nil => exact tested
    | cons x rest => exact .inr ⟨fun h => Bool.noConfusion h.1, tested⟩
  | true =>
    refine .block (asksNip (code.text.now b0.stage.frame) code.text.1 (self0.trans self) e.read
      lined marks.1 marks.2) fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, self1, zero1, mem1⟩ => ?_
    dsimp only at pc1 link1 sp1 g1 self1 zero1 mem1
    subst pc1 mem1
    have calls : Calls G 160 btcdRV64NipNBase ⟨btcdRV64NipNBase, r1, m1⟩ :=
      ⟨rfl, by dsimp only; rw [link1]; decide, g1.trans (g0.trans thread), by
        dsimp only; rw [sp1, sp0]; exact enter0⟩
    cases items with
    | nil =>
      refine code.bool.none 160 _ out calls (by decide) st0 self1 zero1 (by dsimp only; omega)
        fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ spent bad => ?_
      dsimp only at pc2 sp2 g2 spent bad
      rw [link1] at pc2
      subst pc2
      rw [sp1, sp0] at spent
      have b1 := b0.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl) rfl (by decide)
        (by decide)
      have fr1 := b1.stage.frame
      have back := b1.words.get (off := 0) rfl
      rw [show f + word 0 = f from BitVec.add_zero _] at back
      refine .block (refused (code.text.now fr1) code.text.1 (sp2.trans (sp1.trans sp0)) back
        load bad) fun t ⟨pc, sp, g, err, mem⟩ =>
          k t pc sp (g.trans (g2.trans (g1.trans (g0.trans thread)))) ?_ (by rw [err]; exact bad)
      rw [mem]
      exact spent_drop b1.spent (by omega)
    | cons x rest =>
      refine .block (nipSome code.bool.nip calls (by decide) st0 (by simpa using few) self1 zero1)
        fun ⟨_, r2, m2⟩ ⟨⟨pc2, sp2, g2⟩, ptr2, len2, _, fine2, spent, count⟩ => ?_
      dsimp only at pc2 sp2 g2 ptr2 len2 fine2 spent count
      rw [link1] at pc2
      subst pc2
      rw [sp1, sp0] at spent
      have wide : GoSpent G.H f [(f + word 8, 8), (G.vm + 296, 8)] 0 m1 m2 :=
        spent.wider (by simp) le_rfl
      have b1 := b0.step wide rfl (by decide) (by decide)
      have st1 : Items G rest m2 :=
        b0.stage.popped (front := [x]) st0 wide (by dsimp only; omega) count
      have fr1 := b1.stage.frame
      have back := b1.words.get (off := 0) rfl
      rw [show f + word 0 = f from BitVec.add_zero _] at back
      obtain ⟨span, view, short, _⟩ := e.item b1.stage (Stage.peek st)
      have sp3 := sp2.trans (sp1.trans sp0)
      have g3 := g2.trans (g1.trans (g0.trans thread))
      have byte (lt : 0 < x.bytes.length) : DataAccess G.p.readable x.ptr 1 ∧
          readLE m2 x.ptr 1 = word (x.bytes[0]'lt).toNat := by
        have here := view 0 lt
        have allow := (span.2 0 lt).1
        rw [show x.ptr + BitVec.ofNat 64 0 = x.ptr from BitVec.add_zero _] at here allow
        exact ⟨byte_access allow, byte_word here⟩
      by_cases bad : Wide true x.bytes
      · have arrives : ∃ next, (next = 146 ∨ next = 208) ∧
            CheckedArrives G.p ⟨btcdRV64PopIfBoolBase + 82, r2, m2⟩ fun t =>
              t.pc = btcdRV64ConvTTrampolineBase ∧
                t.regs 1 = btcdRV64PopIfBoolBase + word next ∧ t.regs 2 = f ∧
                t.regs 27 = r2 27 ∧ t.regs 10 = btcdRV64ScriptErrorTypeBase ∧
                t.regs 11 = f + word 24 ∧
                ∃ a b c, t.mem = Segwit.puts m2 f [(24, 8, a), (32, 8, b), (40, 8, c)] := by
          obtain ⟨_, some, one⟩ := bad
          by_cases more : 1 < x.bytes.length
          · exact ⟨208, .inr rfl, long more (by omega) _ _ _ _ (code.text.now fr1) code.text.1 sp3
              write' align ⟨fine2, len2⟩⟩
          · have lt : 0 < x.bytes.length := List.length_pos_iff.mpr some
            have single : x.bytes.length = 1 := by omega
            refine ⟨146, .inl rfl, other _ _ _ _ (code.text.now fr1) code.text.1 sp3 write' align
              ⟨fine2, by rw [len2, single]; rfl, by rw [ptr2]; exact (byte lt).1, ?_⟩⟩
            rw [ptr2, (byte lt).2]
            intro same
            refine one ?_
            obtain ⟨b, is⟩ := List.length_eq_one_iff.mp single
            simp only [is, List.getElem_cons_zero] at same ⊢
            have value := congrArg BitVec.toNat same
            rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)] at value
            exact congrArg ([·]) (UInt8.toNat_inj.mp value)
        obtain ⟨next, which, run⟩ := arrives
        refine .block run fun ⟨_, r3, m3⟩ ⟨pc3, link3, sp3', g3', type3, value3, q1, q2, q3,
          mem3⟩ => ?_
        dsimp only at pc3 link3 sp3' g3' type3 value3 mem3
        subst pc3
        have b2 := b1.puts (q := [(0, r 1)]) (st := [(24, 8, q1), (32, 8, q2), (40, 8, q3)])
          (by decide) rfl rfl
        rw [← mem3] at b2
        refine b2.box code.box link3 (by rcases which with rfl | rfl <;> decide) sp3' type3 value3
          rfl (by decide) rfl (by decide) (by decide) (by omega)
          fun ⟨_, r4, m4⟩ pc4 sp4 g4 b3 _ => ?_
        dsimp only at pc4 sp4 g4 b3
        subst pc4
        have back := b3.words.get (off := 0) rfl
        rw [show f + word 0 = f from BitVec.add_zero _] at back
        refine .block (fails which (code.text.now b3.stage.frame) code.text.1 sp4 back load)
          fun t ⟨pc, sp, g, err, mem⟩ =>
            k t pc sp (g.trans (g4.trans (g3'.trans g3))) ?_ (.inl ⟨bad, by rw [err]; decide⟩)
        rw [mem]
        exact spent_drop b3.spent (by omega)
      · have small : x.bytes = [] ∨ x.bytes = [1] := by
          by_contra! no
          exact bad ⟨rfl, no⟩
        refine .block (minimal (code.text.now fr1) code.text.1 sp3 back load fine2 ptr2 len2
          (small.imp (fun h => by rw [h]; rfl) fun h => ?_)) fun t ⟨pc, sp, g, ten, err, mem⟩ =>
            k t pc sp (g.trans g3) ?_ (.inr ⟨bad, ?_, err, by rw [mem]; exact st1⟩)
        · have lt : 0 < x.bytes.length := by rw [h]; decide
          refine ⟨by rw [h]; rfl, (byte lt).2.trans ?_, (byte lt).1⟩
          simp only [h]
          rfl
        · rw [mem]
          exact spent_drop b1.spent (Nat.zero_le _)
        · rw [ten]
          rcases small with h | h <;> rw [h] <;> decide

end BtcLean.Impl.ISA.RV64
