import BtcLean.Impl.ISA.X86.OpCheckSigAnswer
import BtcLean.Impl.ISA.X86.OpCheckSigLinked
import BtcLean.Impl.ISA.X86.OpCheckSigPops

/-!
  # btcd's CHECKSIG opcode from its entry to its return on x86-64

  This joins the two pops, the signature check and the push of the answer. The
  stack may hold any items below the signature and the key.

  Checked claims:
  * Every run from the entry returns. If the check answers true or false, the
    opcode returns nil and the answer replaces the signature and the key on the
    stack. If the check fails, the opcode returns its script error.
  * For a legacy script the answer is that of the Script rule for one ECDSA
    signature check.
  * Apart from the runtime only the length of the stack and the slot of the
    answer change.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend (checkSigAnswer derFault)
open BtcLean.Impl.ISA.Spend.TxRead (body)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args Outcome parseCost)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {main : Word}
  {depth d fee shaFee checkFee askFee index n cap cost : Nat} {I : Word → Prop}
  {start m heap : Memory}
  {q : Args} {cur : Cursor} {flags : Script.Flags} {script sig key : List UInt8} {s : State}
  {ctx : SpendContext} {answer : Except Script.ScriptError Bool} {C : Word → Prop}

/-- What the opcode returns for an answer of the Script rule. The stack had
`n` items below the signature and the key. -/
def Returned (p : Permissions) (H : GoHeap) (vm main : Word) (n : Nat) (flags : Script.Flags)
    (sig : List UInt8) (answer : Except Script.ScriptError Bool) (s t : State) : Prop :=
  match answer with
  | .ok bit => t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ readLE t.mem (vm + 296) 8 = word (n + 1) ∧
      Pushed p H bit (main + word (24 * n)) s.mem t.mem
  | .error _ => ∃ failure, derFault flags sig = some failure ∧
      Outcome p H (some failure) (t.regs 0) (t.regs 3) s.mem t.mem ∧
      readLE t.mem (vm + 296) 8 = word n

/-- What the opcode takes from the heap at most. -/
def opcodeCost (H : GoHeap) (fee shaFee checkFee askFee : Nat) (q : Args) (cur : Cursor)
    (script sig : List UInt8) (m : Memory) : Nat :=
  checkCost H fee (DoubleHash.cost H shaFee) checkFee askFee q cur script sig m + H.charge 1

/-- The cost depends only on the transaction. -/
theorem checkCost_body {hashFee : Nat} (same : body heap (q.vm + 8) = body m (q.vm + 8)) :
    checkCost H fee hashFee checkFee askFee q cur script sig heap =
      checkCost H fee hashFee checkFee askFee q cur script sig m := by
  have ins := congrArg (fun b : TxBody => b.inputs.val.length) same
  have outs := congrArg (fun b : TxBody => b.outputs.val.length) same
  simp only [Spend.TxRead.body_inputs, Spend.TxRead.body_outputs] at ins outs
  simp only [checkCost, BaseVerify.charge, Legacy.charge, Clone.charge, SigParse.Verifier.made, ins,
    outs]

/-- The pops, the check of the signature and the push of the answer. The check
is a premise, so this serves legacy scripts and witness programs. The opcode
itself changes the length of the stack, so its inputs must not depend on this
word. -/
theorem opcode_by {D : Nat}
    (enter : GoEnter p H (1056 + D) 48 here btcdAMD64OpcodeCheckSig I start s)
    (image : Image p I start) (makes : GoType.Makes p lib H d) (deep : 144 ≤ D ∧ 8 + d ≤ D)
    (at_ : s.regs 6 = q.vm)
    (items : Items p H ⟨s.regs 4, 1056 + D, 48⟩ I s.mem q.vm main n cap) (more : n + 1 < cap)
    (size : readLE s.mem (q.vm + 296) 8 = word (n + 2))
    (upper : Source p H ⟨s.regs 4, 1056 + D, 48⟩ s.mem (main + word (24 * (n + 1))) 24)
    (keyAt : RV64.NewEngine.SliceAt s.mem (main + word (24 * (n + 1))) q.key (word key.length)
      q.keyCap)
    (sigAt : RV64.NewEngine.SliceAt s.mem (main + word (24 * n)) q.sig (word sig.length) q.sigCap)
    (given : ∀ heap, GoEffect p writerAssert H (s.regs 4)
        [(q.vm + 296, 8), (s.regs 4 + 8, 40)] 0 s.mem heap →
      Facts p H ⟨s.regs 4, 1056 + D, 48⟩ heap q cur flags script sig key index C)
    (check : ∀ t, Entry (s.regs 4 - word 1056) (s.regs 14) q sig t →
      Kept p H layout (s.regs 4 - word 1056) (s.regs 14) D I start t.mem
        (popped q (readLE s.mem (s.regs 4) 8) key) 0 t.mem →
      GoFrame p H ⟨s.regs 4, 1056 + D, 48⟩ (s.regs 14) I start t.mem →
      GoEffect p writerAssert H (s.regs 4) [(q.vm + 296, 8), (s.regs 4 + 8, 40)] 0 s.mem t.mem →
      Served p lib (Answered p H (s.regs 4 - word 1056) (s.regs 14) D I start t.mem q
        (readLE s.mem (s.regs 4) 8) flags sig answer cost) t)
    (room : cost + H.charge 1 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Returned p H q.vm main n flags sig answer s t ∧
      GoEffect p writerAssert H (s.regs 4) (written q.vm main n ++ [(s.regs 4 + 8, 40)])
        (cost + H.charge 1) s.mem t.mem) s := by
  have user := image.user
  have code := image.code (btcdAMD64OpcodeCheckSigBase, btcdAMD64OpcodeCheckSig) (by simp [texts])
  have nip := image.code (btcdAMD64NipNBase, btcdAMD64NipN) (by simp [texts])
  have make := image.driver (btcdAMD64NewObjectBase, btcdAMD64NewObject)
    (by simp [HashDriver.texts])
  have type := image.data (GoType.one.base, GoType.one.image) (by simp [tables])
  have first := given s.mem .refl
  have held := enter.frame.held
  have fits : layout.top ≤ 1056 + 48 := by decide
  have mine : (q.vm + 296, 8) ∈ [(q.vm + 296, 8)] := .head _
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := D)
    (rs := written q.vm main n) enter le_rfl (by decide)
  subst down
  have b : Stage p H layout [(q.vm + 296, 8)] _ _ D I start s.mem _ 0 s.mem := ⟨b.kept, .refl⟩
  have engine : UserSpan p.readable q.vm 1 := by
    simpa using (user.read first.flagsAt.1.1).field 0 1 (by decide)
  have spare : ∀ x, I x → Outside ([(q.vm + 296, 8)] ++ [(s.regs 4 + 8, 40)]) x := by
    intro x mem r one
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact items.count.apart x mem
    exact enter.frame.spare (l := 8) (show 8 + 40 ≤ 48 by decide) x mem
  refine .block (pops b mine code nip user deep.1 run at_ engine
    (items.within (k := 1056) enter.frame le_rfl fits) more size
    (upper.callee (k := 1056) held le_rfl fits) keyAt sigAt)
    fun t ⟨entry, b, items, count⟩ => ?_
  have effect := b.finish enter (show 1056 ≤ 1056 + D by omega)
  have frame := enter.frame.after effect spare
  have given : Facts p H ⟨s.regs 4 - word 1056, D, layout.top⟩ t.mem q cur flags script sig key
      index C := (given t.mem effect).within (k := 1056) (d := D) frame le_rfl fits
  have left := b.effect.grown.room
  refine (check t entry b.kept frame effect).bind fun u done => ?_
  have b := b.widen (qs := written q.vm main n) fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact .head _
  cases answer with
  | error e =>
    obtain ⟨failure, fault, run, outcome, k⟩ := done
    have ⟨back, effect⟩ := close (b.turn k) run
    refine .done ⟨back, ⟨failure, fault, outcome.before b.effect.grown, ?_⟩,
      effect.weaken (by omega)⟩
    exact (items.kept k).2.trans count
  | ok bit =>
    obtain ⟨site, k⟩ := done
    have ⟨items', count'⟩ := items.kept k
    have given := given.after k
    refine (push_run (b.turn k) site code user make type makes image.opcodes deep.2
      enter.canonical items' (count'.trans count)
      (fun _ => ⟨user.read given.untapped.1.1, given.untapped.2⟩)
      (fun _ => ⟨user.read given.flagsAt.1.1, given.flagsAt.2⟩) (by omega)).bind
      fun v ⟨run, v0, v3, c, count, pushed⟩ => ?_
    have ⟨back, effect⟩ := close c run
    refine .done ⟨back, ⟨v0, v3, count, pushed.before (b.turn k).effect.grown⟩,
      effect.weaken (by omega)⟩

/-- Every run of opcodeCheckSig returns what the Script rule for one ECDSA
signature check says. The opcode itself changes the length of the stack, so
its inputs must not depend on this word. -/
theorem opcode_run (enter : GoEnter p H depth 48 here btcdAMD64OpcodeCheckSig I start s)
    (calls : Calls p lib H d fee shaFee checkFee askFee I start C) (image : Image p I start)
    (deep : 2200 + d ≤ depth) (at_ : s.regs 6 = q.vm)
    (items : Items p H ⟨s.regs 4, depth, 48⟩ I s.mem q.vm main n cap) (more : n + 1 < cap)
    (size : readLE s.mem (q.vm + 296) 8 = word (n + 2))
    (upper : Source p H ⟨s.regs 4, depth, 48⟩ s.mem (main + word (24 * (n + 1))) 24)
    (keyAt : RV64.NewEngine.SliceAt s.mem (main + word (24 * (n + 1))) q.key (word key.length)
      q.keyCap)
    (sigAt : RV64.NewEngine.SliceAt s.mem (main + word (24 * n)) q.sig (word sig.length) q.sigCap)
    (given : ∀ heap, GoEffect p writerAssert H (s.regs 4)
        [(q.vm + 296, 8), (s.regs 4 + 8, 40)] 0 s.mem heap →
      Given p H ⟨s.regs 4, depth, 48⟩ heap q cur flags script sig key index C ∧
        body heap (q.vm + 8) = ctx.tx.body)
    (index_eq : index = ctx.index)
    (room : opcodeCost H fee shaFee checkFee askFee q cur script sig s.mem ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Returned p H q.vm main n flags sig
        (checkSigAnswer flags ctx .base (script.drop cur.sep) sig key) s t ∧
      GoEffect p writerAssert H (s.regs 4) (written q.vm main n ++ [(s.regs 4 + 8, 40)])
        (opcodeCost H fee shaFee checkFee askFee q cur script sig s.mem) s.mem t.mem) s := by
  obtain ⟨D, rfl⟩ : ∃ D, depth = 1056 + D := ⟨depth - 1056, by omega⟩
  refine opcode_by enter image calls.makes ⟨by omega, by omega⟩ at_ items more size upper keyAt
    sigAt (fun heap e => (given heap e).1.toFacts) (fun t entry k frame effect => ?_) room
  have ⟨inputs, tx⟩ := given t.mem effect
  have same : checkCost H fee (DoubleHash.cost H shaFee) checkFee askFee q cur script sig t.mem =
      checkCost H fee (DoubleHash.cost H shaFee) checkFee askFee q cur script sig s.mem :=
    checkCost_body (tx.trans (given s.mem .refl).2.symm)
  have left := effect.grown.room
  unfold opcodeCost at room
  have done := checkSig_linked entry k calls image (by omega) enter.canonical
    (inputs.within (k := 1056) (d := D) (top := layout.top) frame le_rfl
      (show layout.top ≤ 1056 + 48 by decide)) tx index_eq (by omega)
  rwa [same] at done

end BtcLean.Impl.ISA.X86.OpCheckSig
