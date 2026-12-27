import BtcLean.Impl.ISA.ItemSlice
import BtcLean.Impl.ISA.LoopTapOpcodeRule
import BtcLean.Impl.ISA.LoopTapPushed
import BtcLean.Impl.ISA.X86.KeyPathCarry
import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.OpTapscriptOpcode
import BtcLean.Impl.ISA.X86.StackEntry
import BtcLean.Impl.ISA.X86.TapNeeds

/-!
  # btcd's x86-64 opcodeCheckSig in the loop over a tapscript, with two items

  The loop calls the opcode with a stack of at least two items. All bytes that
  the opcode may not change are inputs here. So the fields of the engine that the
  loop itself changes are inputs too.

  Checked claims:
  * The facts of the loop give all premises of the opcode.
  * Every run returns the answer of the BIP342 rule for the state of the loop.
-/

namespace BtcLean.Impl.ISA.X86.TapCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (remaining)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.OpTapscript (TapReturned opcode_tap)
open BtcLean.Impl.ISA.X86.Taproot (CallTools signCost)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (codeSeparatorPosition)

variable {j : Job} {v : Visit} {m : Memory} {lib : Library} {ctx : SpendContext}
  {d e fee most n : Nat} {annex : Option (List UInt8)} {leaf : Hash256} {key sig : Item}
  {rest : List Item} {s : State}

/-- The frame of the opcode for the larger set of inputs. -/
theorem visit_frame (given : Given j v m) (wide : ∀ y, v.I y → tapKept j v m y) :
    GoFrame j.p j.H ⟨v.a.sp, j.need, 48⟩ v.g (tapKept j v m) m m := by
  have top := given.area.2
  exact (spared_frame given.frame fun y mem => (wide y mem).2.2).enter given.area.1 (top := 48)
    (by omega)

/-- The object of the main stack for the larger set of inputs. -/
theorem owned_kept {a : StackArea}
    (own : ScriptStack.Owned j.p j.H a v.I (j.pl.vm + 288) j.pl.main j.pl.rows m) :
    ScriptStack.Owned j.p j.H a (tapKept j v m) (j.pl.vm + 288) j.pl.main j.pl.rows m :=
  { own with
    count := owned_out own.count (by
      rw [BitVec.add_assoc]
      exact .head _)
    array := owned_out own.array (.tail _ (.head _)) }

/-- The tools for the larger set of inputs and for any stack with room for one more call. -/
theorem visit_tools {J : Word → Prop} {less depth : Nat}
    (tools : CallTools j.p lib j.H less v.I m e fee most) (wide : ∀ y, v.I y → J y)
    (deep : 8 + e ≤ depth) : CallTools j.p lib j.H depth J m e fee most :=
  ⟨tools.build.carry wide (fun _ _ => rfl) deep, fun t mem =>
    have text := tools.texts t mem
    ⟨text.1, text.2.1.mono wide, text.2.2⟩⟩

/-- The run of the opcode with two items on the stack. -/
theorem visit_run (given : Given j v s.mem)
    (needs : TapNeeds j lib d e fee most ctx annex leaf) (stack : s.regs 4 = v.a.sp)
    (thread : s.regs 14 = v.g) (self : s.regs 6 = j.pl.vm)
    (o : Opened j v 40 btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s
      (key :: sig :: rest)) :
    Served j.p lib (fun t => Back s t ∧
      TapReturned j.p j.H j.pl.vm j.pl.main j.pl.tap rest.length
        (BitVec.ofInt 32 (tapWeight v.st sig.bytes))
        (tapAnswer ctx annex leaf v.st sig.bytes key.bytes) s t ∧
      GoEffect j.p writerAssert j.H v.a.sp
        (tapChanged j.pl rest.length ++ [(v.a.sp + 8, 40)])
        (signCost j.H fee ⟨leaf, 0, codeSeparatorPosition v.st⟩ annex sig.bytes + j.H.charge 1)
          s.mem t.mem) s := by
  have extra := given.extra
  have known := needs.signs _ _ extra
  have few : rest.length + 2 ≤ j.pl.rows := le_trans (Nat.le_add_right _ _) o.few
  have first := o.stack.2.2.2 key (.head _)
  have second := o.stack.2.2.2 sig (.tail _ (.head _))
  obtain ⟨check, wide⟩ := known.check given needs.tap
    ⟨first.2.2.1, second.2.2.1⟩
  have fr := visit_frame given wide
  have deep := needs.deep
  obtain ⟨D, size⟩ : ∃ D, j.need = 1056 + D := ⟨j.need - 1056, by omega⟩
  have tools := visit_tools (depth := D - 496) (needs.tools _ _ extra) wide (by omega)
  have holds := o.holds
  have owned := o.owned
  have start : GoEnter j.p j.H j.need 48 btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig
      (tapKept j v s.mem) s.mem s :=
    { o.enter with frame := by rw [stack, thread]; exact fr }
  rw [stack, size] at owned
  have owned := owned_kept (v := v) owned
  rw [size] at start fr
  have budget : (j.pl.tap + 60, 4) ∈ cells j.pl v.conds v.room j.ctx.sigVersion := by
    rw [needs.tap]
    exact List.mem_of_getElem? (i := 9) rfl
  have next (k : Nat) : j.pl.vm + 288 + word k = j.pl.vm + word (288 + k) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  have items : OpCheckSig.Items j.p j.H ⟨v.a.sp, 1056 + D, 48⟩ (tapKept j v s.mem)
      s.mem j.pl.vm j.pl.main rest.length j.pl.rows := {
    table := ⟨owned.fixed.1, holds.table⟩
    count := by
      have := owned.count
      rwa [show j.pl.vm + 288 + 8 = j.pl.vm + 296 from next 8] at this
    limit := by
      have one := owned.fixed.2
      have two := holds.limit
      rw [show j.pl.vm + 288 + 16 = j.pl.vm + 304 from next 16] at one two
      exact ⟨one, two⟩
    room := by omega
    small := owned.small
    slot := owned.slot (by omega)
    apart := given.stage.apart.field (24 * rest.length) 24
      (by change _ ≤ 24 * j.pl.rows; omega) }
  have count : readLE s.mem (j.pl.vm + 296) 8 = word (rest.length + 2) := by
    have := holds.count
    rwa [show j.pl.vm + 288 + 8 = j.pl.vm + 296 from next 8] at this
  have upper : Source j.p j.H ⟨v.a.sp, 1056 + D, 48⟩ s.mem
      (j.pl.main + word (24 * (rest.length + 1))) 24 :=
    .owned (owned.slot (by omega : rest.length + 1 < j.pl.rows))
  have sigAt := holds.rows.2.1
  rw [Nat.zero_add] at sigAt
  -- The budget is a cell of the loop.
  obtain ⟨_, _, value, range, _⟩ : TapHolds j.p v.I j.pl.tap v.st s.mem .tapscript :=
    needs.tap ▸ given.holds.tap
  have tally := owned_out (b := v.a) (rs := tapPlaces j.pl)
    ((given.holds.owned _ budget).enter given.frame (d := 1056 + D) (top := 48)
      (by have := given.area.1; omega) given.area.2.ge) (.tail _ (.tail _ (.head _)))
  have lax : ISA.Taproot.discourages s.mem j.pl.vm = false := by
    unfold ISA.Taproot.discourages
    rw [given.holds.engine.flags]
    exact flagWord_known _
  have pointer : key.bytes.length = 32 → key.ptr ≠ 0 := fun long nil => needs.zero (by
    have byte := (first.1.2 0 (by omega)).1
    rwa [show key.ptr + BitVec.ofNat 64 0 = 0 by rw [nil]; rfl] at byte)
  have far := tap_far given needs.tap
  have room : signCost j.H fee ⟨leaf, 0, codeSeparatorPosition v.st⟩ annex sig.bytes +
      j.H.charge 1 ≤ j.H.room s.mem := ((needs.pays _ _).1.trans (Nat.add_le_add_left
    (j.signing_hoard (weight := v.st.validationWeight) (n := v.room)) _)).trans given.rich
  have run := opcode_tap (q := ⟨key.ptr, word key.cap, sig.ptr, word sig.cap, j.pl.vm⟩)
    (w := BitVec.ofInt 32 v.st.validationWeight) (x := j.pl.tap) (n := rest.length) start
    ((needs.image _ _ extra).toImage.now given.frame wide) needs.makes tools
    ⟨⟨by omega, by omega⟩, by omega, by omega⟩ self (by rw [stack]; exact items) (by omega) count
    (by rw [stack]; exact upper) holds.head sigAt (first.slice wide) (second.slice wide)
    pointer check ((needs.cache _ _ extra).now wide fun _ _ => rfl)
    (known.tx.mono fun y mem => ⟨mem.1, wide y mem.2⟩) (by rw [stack]; exact tally)
    value (by rw [weight_int range]; exact range.1) ⟨far.1, far.2.field _ _ (by omega)⟩
    (needs.cached _ given.enough) room
  rw [lax, remaining_weight, weight_int range, stack] at run
  exact run

end BtcLean.Impl.ISA.X86.TapCheck
