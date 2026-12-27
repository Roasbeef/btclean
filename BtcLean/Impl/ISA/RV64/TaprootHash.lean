import BtcLean.Impl.ISA.RV64.SegwitNested
import BtcLean.Impl.ISA.RV64.TaprootBody
import BtcLean.Impl.ISA.RV64.TaprootErrors
import BtcLean.Impl.ISA.RV64.TaprootLoop

/-!
  # The btcd BIP341 signature hash on RV64

  calcTaprootSignatureHashRaw allocates an options object, applies the options
  of its caller, writes the message to a buffer, and returns the tagged hash.
  The options fix the annex and the BIP342 extension. The rest of the function
  treats the object and the hashes that the options store as inputs.

  Checked claims:
  * The function returns the signature hash of the reference for each hash type
    that BIP341 defines.
  * It returns an error exactly if the reference has no signature hash.
  * It restores the platform registers, and it changes only its own stack, the
    argument slots and new objects.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link list : Word}
  {D depth e low fee price cost i most : Nat} {I J : Word → Prop} {start m : Memory} {s : State}
  {v : Args} {kind : UInt8} {outs : List TxOut} {cs : Choices} {A : StackArea} {tx : Tx}

/-- The program parts serve a callee with more inputs. -/
theorem Tools.widen (h : Tools p lib H depth I start e fee most) (f : GoFrame p H A g I start m) :
    Tools p lib H depth (fun x => I x ∨ J x) m e fee most :=
  { h with
    texts := fun t mem => (h.texts t mem).widen f
    constants := fun t mem => (h.constants t mem).widen f
    types := fun k => (h.types k).widen f
    buffer := h.buffer.widen (fun _ => .inl) f.same
    wire := h.wire.widen (fun _ => .inl) f.same
    writers := h.writers.widen (fun _ => .inl) f.same
    tagged := h.tagged.widen (fun _ => .inl) f.same }

/-- The heap that one call takes. -/
def totalCost (H : GoHeap) (fee price : Nat) (cs : Choices) : Nat :=
  H.charge 64 + price * cs.length + bodyCost H fee

/-- The answer in the return registers. A hash lies in a new object of 32
bytes, and otherwise the error is not nil. -/
def Returned (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (start : Memory)
    (hash : Option Hash256) (t : State) : Prop :=
  match hash with
  | some hash => ∃ d, t.regs 10 = d ∧ t.regs 11 = 32 ∧ t.regs 12 = 32 ∧ t.regs 13 = 0 ∧
      t.regs 14 = 0 ∧ GoOwned p H a I d 32 t.mem ∧ (∀ j, j < 32 → ¬H.live start (d + word j)) ∧
      ShaReply.argument t.mem d 32 = hash.bytes
  | none => t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0 ∧ t.regs 13 ≠ 0

/-- The conclusion for the frame of the function itself. -/
private def Ends (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (cost : Nat) (hash : Option Hash256) (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + 192 ∧ t.regs 27 = g ∧
    Returned p H ⟨sp, depth, 280⟩ I start hash t ∧
    GoLocals writerAssert p H ⟨sp, depth, 280⟩ g I start start area [] cost t.mem

/-- The function returns after its options have run. -/
private theorem rest {q : Word} {os : List (Word × Nat)} {x : Picked}
    (h : Ready p H sp g depth I start start (here + 142) (saved link q v) cost s)
    (tools : Tools p lib H depth I start e fee most) (args : Given p I start v kind i outs most)
    (chosen : Chosen p H ⟨sp, depth, 280⟩ I start os q x s.mem) (deep : e + 64 ≤ depth)
    (even : link &&& ~~~1 = link) (room : cost + bodyCost H fee ≤ H.room start)
    (body_ : tx.body = TxRead.body start v.tx) :
    Served p lib (Ends p H sp g link depth I start (cost + bodyCost H fee)
      (Script.Sighash.taproot outs tx i kind x.1 x.2)) s := by
  have code : Linked p I start (here, btcdRV64TaprootSignatureHash) := tools.texts _ (.head _)
  have typed : typeWord v = kind.toBitVec.zeroExtend 64 := args.typed
  cases valid : isValidHashType kind with
  | false =>
    rw [Script.Sighash.Taproot.taproot_eq_none_of_isValidHashType_eq_false _ _ _ _ _ valid]
    refine .block (reject h code (by simp [saved]) typed valid) fun t ht => ?_
    refine .block (fail ht (.inl ⟨rfl, rfl, rfl⟩) code (tools.constants _ (by simp [constants]))
      (.head _) even) fun u ⟨upc, u2, u27, u10, u11, u12, u13, um⟩ => .done ?_
    refine ⟨upc, u2, u27, ⟨u10, u11, u12, u13⟩, ?_⟩
    rw [um]
    exact (ht.locals.forget fun _ no => by cases no).weaken (by omega)
  | true =>
    have frame := h.locals.frame
    have inner := chosen.frame frame
    have grown := h.locals.effect.grown
    have env : Env p lib H depth (Among I os) s.mem e fee v kind i outs q x.1 x.2 most :=
      { tools.widen frame with
        inputs := { args.kept frame.same fun _ => .inl with
          valid := valid
          options := chosen.holds } }
    have same : tx.body = TxRead.body s.mem v.tx :=
      body_.trans (args.tx.body fun x mem => frame.same x mem.2).symm
    have ready : Ready p H sp g depth (Among I os) s.mem s.mem (here + 142) (saved link q v) 0 s :=
      ⟨h.pc, h.stack, h.thread, inner, .refl, h.locals.holds, h.locals.inside, h.locals.cached⟩
    have whole {t : State} (locals : GoLocals writerAssert p H ⟨sp, depth, 280⟩ g (Among I os) s.mem
        s.mem area [] (0 + bodyCost H fee) t.mem) :
        GoLocals writerAssert p H ⟨sp, depth, 280⟩ g I start start area [] (cost + bodyCost H fee)
          t.mem :=
      ((h.locals.forget fun _ no => by cases no).step (os := []) (rs := area) locals.effect
        (fun _ no => by cases no) (fun _ no => by cases no) (by decide)
          (by change ∀ r ∈ area, r.1 + r.2 ≤ 280; decide)).weaken
          (by omega)
    refine body ready env deep even (by have := grown.room; omega) (fun one late t ht => ?_)
      fun fits t d ⟨tpc, t2, t27⟩ t10 t11 t12 t13 t14 own free hash locals => .done ?_
    · rw [Script.Sighash.Taproot.taproot_eq_none_of_single_of_length_le _ _ _ one
        (by rw [same, TxRead.body_outputs]; omega)]
      refine .block (fail ht (.inr ⟨rfl, rfl, rfl⟩) env.code
        (env.constants _ (by simp [constants])) (.head _) even)
        fun u ⟨upc, u2, u27, u10, u11, u12, u13, um⟩ => .done ?_
      refine ⟨upc, u2, u27, ⟨u10, u11, u12, u13⟩, whole ?_⟩
      rw [um]
      exact ht.locals.forget fun _ no => by cases no
    refine ⟨tpc, t2, t27, ?_, whole locals⟩
    rw [Script.Sighash.taproot, env.inputs.whole same fits]
    exact ⟨d, t10, t11, t12, t13, t14, { own with apart := fun y mem => own.apart y (.inl mem) },
      fun j hj was => free j hj (grown.live _ was), hash⟩

/-- calcTaprootSignatureHashRaw returns the BIP341 signature hash of the
reference, or an error if there is none. Its options may use `low` bytes of
stack. -/
theorem run (tools : Tools p lib H (D - 192) I s.mem e fee most)
    (args : Given p I s.mem v kind i outs most) (body_ : tx.body = TxRead.body s.mem v.tx)
    (offers : Offers p lib H low price I s.mem list cs)
    (passes : Passes v list (word cs.length) s.regs) (pc : s.pc = here) (stack : s.regs 2 = S)
    (frame : GoFrame p H ⟨S, D, 88⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 256 ≤ D ∧ low + 192 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (room : totalCost H fee price cs ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Returned p H ⟨S, D, 88⟩ I s.mem (Script.Sighash.taproot outs tx i kind (picked cs).1
        (picked cs).2) t ∧
      GoEffect p writerAssert H S [(S + 8, 80)] (totalCost H fee price cs) s.mem t.mem) s := by
  unfold totalCost at room ⊢
  have code : Linked p I s.mem (here, btcdRV64TaprootSignatureHash) := tools.texts _ (.head _)
  have empty : GoLocals writerAssert p H ⟨S, D, 88⟩ (s.regs 27) I s.mem s.mem [(8, 80)] [] 0
      s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (enter code empty (by omega) pc stack rfl rfl passes) fun t ⟨ht, t1, t10⟩ => ?_
  refine ht.make tools.texts .options (tools.types .options) tools.makes (by omega) t1 (by decide)
    t10 (of_decide_eq_true rfl) (by change 0 + H.charge 64 ≤ _; omega)
    fun t o u10 align fresh free zero effect ht => ?_
  refine options ht code u10 (.empty fresh (align rfl) zero) offers (by omega)
    (by change 0 + H.charge 64 + _ ≤ _; omega) fun t os ht chosen => ?_
  refine (rest ht tools args chosen (by omega) even
    (by change 0 + H.charge 64 + _ + _ ≤ _; omega) body_).mono
    fun u ⟨upc, u2, u27, answer, locals⟩ => ⟨⟨upc, ?_, u27⟩, ?_, ?_⟩
  · rw [u2, stack]
    exact BitVec.sub_add_cancel _ _
  · revert answer
    unfold Returned
    split
    · exact fun ⟨d, a, b, c, d', e, own, free, hash⟩ =>
        ⟨d, a, b, c, d', e, GoOwned.higher (k := 192) own frame (by dsimp only; omega), free, hash⟩
    exact id
  have done := GoLocals.higher (k := 192) (a := ⟨S, D, 88⟩) (area := [(8, 80)]) (l := []) locals
    frame (by dsimp only; omega)
  exact done.effect.weaken (by change 0 + H.charge 64 + _ + _ ≤ _; omega)

end BtcLean.Impl.ISA.RV64.Taproot
