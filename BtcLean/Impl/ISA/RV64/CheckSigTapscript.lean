import BtcLean.Impl.ISA.LoopCursor
import BtcLean.Impl.ISA.LoopLeafItem
import BtcLean.Impl.ISA.LoopLeafStretch
import BtcLean.Impl.ISA.RV64.CheckSigPopped
import BtcLean.Impl.ISA.RV64.CheckSigPush
import BtcLean.Impl.ISA.RV64.CheckVerify
import BtcLean.Impl.ISA.RV64.NumberNip
import BtcLean.Impl.ISA.RV64.OpTapscriptRun
import BtcLean.Impl.ISA.RV64.TapscriptNeeds

/-!
  # btcd's RV64 opcodeCheckSig in a tapscript

  This joins the two pops, the BIP342 signature check and the push into one
  statement about the Script rule. The script loop calls the function with any
  stack and any budget.

  Checked claims:
  * For every stack the function does what the Script rule for OP_CHECKSIG says.
    It returns an error if and only if the rule fails.
  * After an answer the memory holds the new stack and the lower budget.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSigLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Loop (Entered Follows TapscriptNeeds)
open BtcLean.Impl.ISA.RV64.Taproot (CallTools error_signCost signCost)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (Budget charged remaining)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (checkSig codeSeparatorPosition)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

variable {j : Job} {v : Visit} {m m1 : Memory} {lib : Library} {spend : SpendContext}
  {annex : Option (List UInt8)} {leaf : Hash256} {depth e fee most size d cost : Nat} {op : UInt8}
  {rs : List (Word × Nat)} {l : List (Nat × Word)}

/-- The code and the services with all bytes that the opcode leaves alone as
inputs. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Loop.TapscriptNeeds.tools
    (M : TapscriptNeeds j lib spend annex leaf depth e fee most) (g : Given j v m)
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l m1) :
    CallTools j.p lib j.H (depth - 480) (Rest j v m) m1 e fee most ∧
      ∀ t, Linked j.p v.I m t → Linked j.p (Rest j v m) m1 t := by
  have all : (fun x => v.I x ∨ Rest j v m x) = Rest j v m := funext fun x =>
    propext ⟨fun h => h.elim (g.rest_input M.version x) id, .inr⟩
  have f : GoFrame j.p j.H _ v.g v.I m m1 := b.stage.frame
  refine ⟨?_, fun t known => ?_⟩
  · have := (M.calls _ _ g.extra).widen (J := Rest j v m) f
    rwa [all] at this
  have := known.widen (J := Rest j v m) f
  rwa [all] at this

/-- With two items on the stack the opcode runs the signature check and pushes
its answer, or it returns an error. -/
theorem leaf_run (M : TapscriptNeeds j lib spend annex leaf depth e fee most)
    (code : ByteCode (ground j v m) lib e)
    (nip : Linked j.p v.I m (btcdRV64NipNBase, btcdRV64NipN)) (given : Given j v m)
    {key sig : Item} {rest : List Item} {r : Nat → Word}
    (even : r 1 &&& ~~~1 = r 1) (stack : r 2 = v.a.sp) (thread : r 27 = v.g) (self : r 14 = j.pl.vm)
    (loaded : Items (ground j v m) (key :: sig :: rest) m) (few : rest.length + 2 ≤ j.pl.rows)
    (eq : v.st.stack = key.bytes :: sig.bytes :: rest.map Item.bytes) :
    Served j.p lib (fun t => Back ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ t ∧
      After j v m (checkSig j.ctx false v.st) (t.regs 10) t.mem)
      ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ := by
  have version := M.version
  have deep := M.deep
  have area := given.area.1
  have enough := given.rich
  let ext : ScriptPathExtension :=
    { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition v.st }
  have price := (M.pays ext sig.bytes).1
  have part := j.signing_hoard (weight := v.st.validationWeight) (n := v.room) (sig := sig.bytes)
  refine .block (popped (G := ground j v m) (d := v.a.depth) code.text nip
    ⟨rfl, even, thread, by dsimp only; rw [stack]; exact given.stage.enter le_rfl (by
      have := given.area.2
      omega)⟩ (by omega) loaded few self) fun s1 ⟨pc1, sp1, g1, regs1, b1, st1⟩ => ?_
  dsimp only at sp1 b1
  rw [stack] at sp1 b1
  have seenKey := loaded.2.2.2 key (.head _)
  have seenSig := loaded.2.2.2 sig (.tail _ (.head _))
  have same := given.rest_same b1
  have still : ∀ y, v.I y → Rest j v m y ∧ s1.mem y = m y := fun y mem =>
    ⟨given.rest_input version y mem, same y (given.rest_input version y mem)⟩
  have room : signCost j.H fee ext annex sig.bytes ≤ j.H.room s1.mem := by
    have := b1.spent.grown.room
    change j.H.room m ≤ j.H.room s1.mem + 0 at this
    omega
  have locals := given.rest_locals version (C := writerAssert) (D := depth)
    (fields := OpTapscript.held (operands j.pl.vm key sig) (r 1) sig.bytes key.bytes) b1
    (by omega) (by decide) (M.cached _ (le_trans (by simpa using error_signCost) room)) (by simp)
    (by simp [eights, ground])
  obtain ⟨budget, number⟩ := given.rest_budget version (D := depth) b1 (by omega)
  have tap := given.holds.tap
  rw [version] at tap
  obtain ⟨line, -, -, range, -, -⟩ := tap
  obtain ⟨tools, linked⟩ := M.tools given b1
  refine (OpTapscript.tapscriptRun (q := operands j.pl.vm key sig) (key := key.bytes)
    (sig := sig.bytes) (ext := ext) (x := j.pl.tap) (I := Rest j v m)
    ⟨pc1, sp1, g1, locals⟩ regs1 tools (linked _ (M.texts _ _ given.extra).1)
    (item_slice seenKey still) (item_slice seenSig still)
    (fun size => item_some seenKey M.null (by omega))
    (given.leaf_later version (M.leaf _ _ given.extra) ⟨seenKey.2.2.1, seenSig.2.2.1⟩ same)
    ((M.cache _ _ given.extra).now (fun y mem => (still y mem.2).1) fun y mem => (still y mem.2).2)
    budget line even ⟨deep.1, deep.2.1⟩ room).bind fun t ⟨done, later⟩ => ?_
  rw [number, show Taproot.discourages s1.mem (operands j.pl.vm key sig).vm = false from
    given.leaf_flag fun y mem => (still y mem).2] at done
  rw [number] at later
  change OpTapscript.Answered _ _ _ _ _ _ _ _ _ _ _
    (leafAnswer spend annex leaf v.st sig.bytes key.bytes) _ t at done
  have spent := given.check_spent version b1 (by omega) done.locals
  have top : v.a.sp - word 1056 + word 1056 = r 2 := (BitVec.sub_add_cancel _ _).trans stack.symm
  cases answer : leafAnswer spend annex leaf v.st sig.bytes key.bytes with
  | none =>
    rw [answer] at done
    obtain ⟨⟨pc, sp, g, bad⟩, -⟩ := done
    obtain ⟨err, rule⟩ := checkSig_leaf_none version M.checker eq answer
    rw [rule]
    exact .done ⟨⟨pc, sp.trans top, g.trans thread.symm⟩,
      weighed_refused version spent (by omega) bad⟩
  | some bit =>
    have fine := tapscriptCheck_enough answer
    have pays : j.hoard (leafWeight v.st sig.bytes) v.room + _ = _ := j.hoard_check fine
    have h := given.settled version (d := v.a.depth - 1056) (q := [(0, r 1), (1096, j.pl.vm),
        (360, word sig.bytes.length)]) (weight := leafWeight v.st sig.bytes) b1 st1 (by omega)
      (by omega) done.locals (later fine) (by simp) rfl (leafWeight_nonneg answer range.1)
    rw [answer] at done
    rw [checkSig_leaf_some version M.checker eq answer]
    -- The push of the answer.
    have finish {c : Nat} {u : State} (fit : c ≤ j.H.charge 1)
        (push : Published (ground j v m) (v.a.sp - word 1056) (r 1)
          (v.a.depth - 1056) c
          [(0, r 1), (1096, j.pl.vm), (360, word sig.bytes.length)] rest bit t.mem u) :
        Back ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ u ∧ After j v m (.ok { v.st with
          stack := Script.Interpreter.encodeBool bit :: rest.map Item.bytes,
          validationWeight := leafWeight v.st sig.bytes }) (u.regs 10) u.mem := by
      obtain ⟨pc, sp, g, nil, b, push⟩ := push
      exact ⟨⟨pc, sp.trans top, g.trans thread.symm⟩,
        h.pushed given version b push (by omega) nil⟩
    have space : rest.length < (ground j v m).rows := by change _ < j.pl.rows; omega
    cases bit with
    | false =>
      obtain ⟨engine, run⟩ := done
      exact (pushFalse code h.body h.items space rfl rfl even run.pc run.stack run.thread
        engine).mono fun _ => finish (Nat.zero_le _)
    | true =>
      obtain ⟨tested, run⟩ := done
      refine (pushTrue code h.body h.items space rfl rfl rfl even run.pc run.stack run.thread
        tested.1 (by omega) ?_).mono fun _ => finish le_rfl
      have := h.spent.grown.room
      change j.H.charge 1 ≤ j.H.room t.mem
      omega

/-- btcd's opcodeCheckSig follows the Script rule for OP_CHECKSIG in a
tapscript. -/
theorem checkSig_leaf (M : TapscriptNeeds j lib spend annex leaf depth e fee most)
    (code : ∀ v m, j.extra v.I m → ByteCode (ground j v m) lib e)
    (nip : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64NipNBase, btcdRV64NipN))
    (box : ∀ v m, j.extra v.I m → BoxCode (ground j v m) lib) :
    Follows j lib btcdRV64OpcodeCheckSigBase op (checkSig j.ctx false) := by
  rintro v ⟨_, r, m⟩ - ⟨rfl, even, stack, thread, ⟨-, -, -, -, self⟩, given⟩
  dsimp only at even stack thread self given ⊢
  obtain ⟨items, eq, loaded, few⟩ := given.items
  replace few := Nat.le_of_add_right_le few
  have deep := M.deep
  have area := given.area.1
  have enough := given.enough
  have short : j.H.charge 24 ≤ j.fee := (Nat.le_add_right _ _).trans M.empty.1
  -- A stack with fewer than two items is refused.
  have refuse {items : List Item} (loaded : Items (ground j v m) items m)
      (few : items.length < 2) (fails : ∃ err, checkSig j.ctx false v.st = .error err) :
      Served j.p lib (fun t => Back ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ t ∧
        After j v m (checkSig j.ctx false v.st) (t.regs 10) t.mem)
        ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ := by
    obtain ⟨err, rule⟩ := fails
    rw [rule]
    refine CheckSigLoop.short (G := ground j v m) (d := v.a.depth) (code _ _ given.extra).text
      (nip _ _ given.extra) (nip_fails (nip _ _ given.extra) (box _ _ given.extra)
        given.holds.engine.write)
      ⟨rfl, even, thread, by dsimp only; rw [stack]; exact given.stage.enter le_rfl (by
        have := given.area.2
        omega)⟩
      (by omega) loaded few self (short.trans enough) fun t back spent bad => .done ⟨back, ?_⟩
    dsimp only at spent
    rw [stack] at spent
    exact weighed_refused M.version (spent.wider (by simp [slots, ground, weighedCells]) le_rfl)
      (short.trans (Nat.le_add_right _ _)) bad
  match items, eq, loaded, few with
  | [], eq, loaded, _ => exact refuse loaded (by decide) (checkSig_short eq (by decide))
  | [_], eq, loaded, _ => exact refuse loaded (by simp) (checkSig_short eq (by simp))
  | key :: sig :: rest, eq, loaded, few =>
    exact leaf_run M (code _ _ given.extra) (nip _ _ given.extra) given even stack thread self
      loaded few eq

end BtcLean.Impl.ISA.RV64.CheckSigLoop
