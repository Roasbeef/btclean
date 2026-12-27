import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.RV64.CheckSigTapscript
import BtcLean.Impl.ISA.RV64.PushNumber
import BtcLean.Impl.ISA.RV64.SigAddPops
import BtcLean.Impl.ISA.RV64.SigAddRun

/-!
  # btcd's RV64 opcodeCheckSigAdd in a tapscript

  This joins the three pops, the BIP342 signature check and the push of the
  count into one statement about the Script rule. The script loop calls the
  function with any stack and any budget.

  Checked claims:
  * For every stack the function does what the Script rule for OP_CHECKSIGADD
    says. It returns an error if and only if the rule fails.
  * After an answer the memory holds the new stack and the lower budget.
-/

namespace BtcLean.Impl.ISA.RV64.SigAdd

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.CheckSigLoop (operands)
open BtcLean.Impl.ISA.RV64.Loop (Entered Follows TapscriptNeeds)
open BtcLean.Impl.ISA.RV64.Taproot (error_signCost signCost)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (checkSigAdd codeSeparatorPosition readNumber)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

variable {j : Job} {v : Visit} {m : Memory} {lib : Library} {spend : SpendContext}
  {annex : Option (List UInt8)} {leaf : Hash256} {depth e fee most : Nat} {op : UInt8} {n : Int}

/-- The register of the count holds the number that the rule pushes. -/
private theorem counted_eq (n : Int) (bit : Bool) :
    counted (BitVec.ofInt 64 n) bit = BitVec.ofInt 64 (n + if bit then 1 else 0) := by
  cases bit with
  | false => simp [counted]
  | true => simp [counted, BitVec.ofInt_add]

/-- After the pops the opcode runs the signature check and pushes the count, or
it returns an error. -/
theorem count_run (M : TapscriptNeeds j lib spend annex leaf depth e fee most)
    (code : PushCode (ground j v m) lib) (text : Linked j.p v.I m addText) (given : Given j v m)
    {key num sig : Item} {rest : List Item} {r : Nat → Word} {pc : Word} {s1 : State}
    (even : r 1 &&& ~~~1 = r 1) (stack : r 2 = v.a.sp) (thread : r 27 = v.g)
    (loaded : Items (ground j v m) (key :: num :: sig :: rest) m)
    (few : rest.length + 3 ≤ j.pl.rows)
    (eq : v.st.stack = key.bytes :: num.bytes :: sig.bytes :: rest.map Item.bytes)
    (count : readNumber num.bytes = .ok n)
    (h : Pops (ground j v m) v.a.depth ⟨pc, r, m⟩ key sig rest n s1) :
    Served j.p lib (fun t => Back ⟨pc, r, m⟩ t ∧
      After j v m (checkSigAdd j.ctx v.st) (t.regs 10) t.mem) s1 := by
  have version := M.version
  have deep := M.deep
  have area := given.area.1
  have enough := given.rich
  let ext : ScriptPathExtension :=
    { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition v.st }
  have price := (M.pays ext sig.bytes).2
  have part := j.signing_hoard (weight := v.st.validationWeight) (n := v.room) (sig := sig.bytes)
  obtain ⟨pc1, sp1, g1, slice1, fine1, b1, st1⟩ := h
  dsimp only at sp1 b1
  rw [stack] at sp1 b1
  have seenKey := loaded.2.2.2 key (.head _)
  have seenSig := loaded.2.2.2 sig (.tail _ (.tail _ (.head _)))
  have same := given.rest_same b1
  have still : ∀ y, v.I y → Rest j v m y ∧ s1.mem y = m y := fun y mem =>
    ⟨given.rest_input version y mem, same y (given.rest_input version y mem)⟩
  have room : j.fee + j.hoard v.st.validationWeight v.room ≤
      j.H.room s1.mem + j.H.charge 24 := by
    have := b1.spent.grown.room
    change j.H.room m ≤ j.H.room s1.mem + j.H.charge 24 at this
    omega
  have room1 : signCost j.H fee ext annex sig.bytes ≤ j.H.room s1.mem := by omega
  have locals := given.rest_locals version (C := writerAssert) (D := depth)
    (fields := popped (operands j.pl.vm key sig) (r 1) (BitVec.ofInt 64 n) key.bytes) b1
    (by omega) (by decide) (M.cached _ (le_trans (by simpa using error_signCost) room1)) (by simp)
    (by simp [eights, ground])
  obtain ⟨budget, number⟩ := given.rest_budget version (D := depth) b1 (by omega)
  have tap := given.holds.tap
  rw [version] at tap
  obtain ⟨line, -, -, range, -, -⟩ := tap
  obtain ⟨tools, linked⟩ := M.tools given b1
  refine (sigAddRun (q := operands j.pl.vm key sig) (key := key.bytes)
    (sig := sig.bytes) (ext := ext) (x := j.pl.tap) (I := Rest j v m)
    ⟨pc1, sp1, g1, locals⟩ slice1 fine1 tools (linked _ text)
    (item_slice seenKey still) (item_slice seenSig still)
    (fun size => item_some seenKey M.null (by omega))
    (given.leaf_later version (M.leaf _ _ given.extra) ⟨seenKey.2.2.1, seenSig.2.2.1⟩ same)
    ((M.cache _ _ given.extra).now (fun y mem => (still y mem.2).1) fun y mem => (still y mem.2).2)
    budget line even ⟨deep.1, deep.2.1⟩ room1).bind fun t ⟨done, later⟩ => ?_
  rw [number, show Taproot.discourages s1.mem (operands j.pl.vm key sig).vm = false from
    given.leaf_flag fun y mem => (still y mem).2] at done
  rw [number] at later
  change Answered _ _ _ _ _ _ _ _ _ _ _
    (leafAnswer spend annex leaf v.st sig.bytes key.bytes) _ t at done
  have spent := given.check_spent version b1 (by omega) done.locals
  have top : v.a.sp - word 1016 + word 1016 = r 2 := (BitVec.sub_add_cancel _ _).trans stack.symm
  cases answer : leafAnswer spend annex leaf v.st sig.bytes key.bytes with
  | none =>
    rw [answer] at done
    obtain ⟨⟨pc, sp, g, bad⟩, -⟩ := done
    obtain ⟨err, rule⟩ := checkSigAdd_leaf_none version M.checker eq count answer
    rw [rule]
    exact .done ⟨⟨pc, sp.trans top, g.trans thread.symm⟩,
      weighed_refused version spent (by dsimp only [ground]; omega) bad⟩
  | some bit =>
    have fine := tapscriptCheck_enough answer
    have pays : j.hoard (leafWeight v.st sig.bytes) v.room + _ = _ := j.hoard_check fine
    have h := given.settled version (d := v.a.depth - 1016) (q := [(0, r 1)])
      (weight := leafWeight v.st sig.bytes) b1 st1 (by omega) (by omega) done.locals (later fine)
      (by simp) rfl (leafWeight_nonneg answer range.1)
    rw [answer] at done
    rw [checkSigAdd_leaf_some version M.checker eq count answer]
    obtain ⟨run, link, self, arg⟩ := done
    obtain ⟨_, r2, m2⟩ := t
    obtain ⟨pc2, sp2, g2, -⟩ := run
    dsimp only at pc2 sp2 g2 link self arg h ⊢
    subst pc2
    have left := h.spent.grown.room
    change j.H.room m ≤ j.H.room m2 + (j.H.charge 24 + signCost j.H fee ext annex sig.bytes) at left
    have size := read_small count
    have fr := h.body.stage.frame
    refine pushInt (d := v.a.depth - 1016) (n := n + if bit then 1 else 0) code
      ⟨rfl, by dsimp only; rw [link]; cases bit <;> decide, g2, by
        dsimp only
        rw [sp2]
        exact h.body.stage.enter le_rfl (by dsimp only; omega)⟩ (by omega) h.items
      (show _ < j.pl.rows by omega) self
      (arg.trans (counted_eq n bit)) (by split <;> omega)
      (by change j.H.charge 9 ≤ j.H.room m2; omega)
      fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3⟩ spent3 push => ?_
    dsimp only at pc3 sp3 g3 spent3 push
    rw [link] at pc3
    subst pc3
    rw [sp2] at spent3
    have b3 := h.body.step (o := 8) (n := 16) spent3 rfl (by decide) (by decide)
    have load := b3.words.get (off := 0) rfl
    rw [show v.a.sp - word 1016 + word 0 = v.a.sp - word 1016 from BitVec.add_zero _] at load
    rw [show pushed bit = sigAdd + if bit then 750 else 846 by cases bit <;> rfl]
    refine .block (OpCheckSig.returns_arrive (leaveAdd (r := r3)
      (k := if bit then 750 else 846) (text.now b3.stage.frame) text.1
      (by cases bit <;> simp) (sp3.trans sp2) load even
      (by simpa [word] using b3.stage.frame.load (off := 0) (by dsimp only; omega) rfl)))
      fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, nil, mem4⟩ => .done ?_
    dsimp only at pc4 sp4 g4 nil mem4 ⊢
    subst mem4
    exact ⟨⟨pc4, sp4.trans top, g4.trans (g3.trans (g2.trans thread.symm))⟩,
      h.pushed given version b3 push (by dsimp only [ground]; omega) nil⟩

/-- btcd's opcodeCheckSigAdd follows the Script rule for OP_CHECKSIGADD in a
tapscript. -/
theorem checkSigAdd_leaf (M : TapscriptNeeds j lib spend annex leaf depth e fee most)
    (text : ∀ I m, j.extra I m → Linked j.p I m addText)
    (pop : ∀ v m, j.extra v.I m → PopCode (ground j v m) lib)
    (push : ∀ v m, j.extra v.I m → PushCode (ground j v m) lib) :
    Follows j lib btcdRV64OpcodeCheckSigAddBase op (checkSigAdd j.ctx) := by
  rintro v ⟨_, r, m⟩ - ⟨rfl, even, stack, thread, ⟨-, -, -, -, self⟩, given⟩
  dsimp only at even stack thread self given ⊢
  obtain ⟨items, eq, loaded, few⟩ := given.items
  replace few := Nat.le_of_add_right_le few
  have version := M.version
  have deep := M.deep
  have area := given.area.1
  have top := given.area.2
  have enough := given.enough
  have short : j.H.charge 24 + j.H.charge 24 ≤ j.fee := by
    have := M.empty.2
    omega
  have engine : Engine j.p v.I j.ctx j.pl m := given.holds.engine
  have tap := given.mode
  rw [version] at tap
  -- The two stores of the return address do not change the engine.
  have some : ∀ x y, readLE (puts m (v.a.sp - word 1016) [(0, 8, x), (0, 8, y)])
      (j.pl.vm + 424) 8 ≠ 0 := fun x y => by
    have b0 : Body (ground j v m) (v.a.sp - word 1016) (j.need - 1016) 1016 40
        (home (ground j v m)) m 0 [(0, readLE m (v.a.sp - word 1016) 8)] m :=
      given.body (by omega) rfl fun _ h => h
    have b1 := b0.puts (st := [(0, 8, x), (0, 8, y)]) (q := [(0, y)]) (by decide) rfl rfl
    have wide : GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion)
        j.fee m (puts m (v.a.sp - word 1016) [(0, 8, x), (0, 8, y)]) :=
      (b1.changed (Nat.zero_le _)).wider (fun q mem => by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .head _
        simp only [home, ground, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> simp [cells, openWords]) le_rfl
    have quiet := given.holds.quiet given.frame top.ge wide (j.pl.vm + 424, 8)
      (by simp [stillWords])
    have := read_first quiet (engine.read.field 424 8 (by decide)).1 (k := 8) (by decide)
    rw [this.trans engine.tap]
    exact tap.1
  refine pops (G := ground j v m) (d := v.a.depth) (text _ _ given.extra) (pop _ _ given.extra)
    ⟨rfl, even, thread, by dsimp only; rw [stack]; exact given.stage.enter le_rfl (by omega)⟩
    (by omega) loaded (show _ ≤ j.pl.rows by omega) self (by dsimp only; rw [stack]; exact some)
    (short.trans enough) (fun why t back spent bad => .done ⟨back, ?_⟩)
    fun key num sig rest n split count t done => ?_
  · dsimp only at spent
    rw [stack] at spent
    obtain ⟨err, rule⟩ : ∃ err, checkSigAdd j.ctx v.st = .error err := by
      rcases why with few | ⟨key, num, rest, rfl, bad⟩
      · exact checkSigAdd_short (by rw [eq, List.length_map]; exact few)
      match rest, eq with
      | [], eq => exact checkSigAdd_short (by rw [eq]; simp)
      | sig :: rest, eq => exact checkSigAdd_leaf_number eq bad
    rw [rule]
    exact weighed_refused version (spent.wider (by simp [slots, ground, weighedCells]) le_rfl)
      (short.trans (Nat.le_add_right _ _)) bad
  subst split
  exact count_run M (push _ _ given.extra) (text _ _ given.extra) given even stack thread loaded
    (by simp only [List.length_cons] at few; omega) eq count done

end BtcLean.Impl.ISA.RV64.SigAdd
