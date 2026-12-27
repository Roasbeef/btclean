import BtcLean.Impl.ISA.RV64.OpCheckSigCallers

/-!
  # The RV64 CHECKSIG opcode inside a step of the engine

  Checked claims:
  * The call from the dispatcher gives the opcode both operands.
  * After a verdict, Step continues behind the opcode with one item less.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Digest (Service)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {live : Word → Prop}
  {old pair main data index ra : Word} {bytes : List UInt8} {pos cap ordinal count d : Nat}
  {m first : Memory} {step w : State}

/-- The dispatcher has called the opcode with both operands on the main stack. -/
theorem operands (three : c.rows = 1003)
    (call : HandlerCall 172 btcdRV64OpcodeCheckSigBase (btcdRV64DispatchOpcodeBase + 2760)
      (dispatchBase old) c.vm c.thread w)
    (at_ : HandlerFrame p live first old c.vm main ra c.thread data index bytes pos cap (d + 2)
      ordinal count step w)
    (link : c.back = btcdRV64DispatchOpcodeBase + 2760)
    (outer : c.outer = btcdRV64ExecuteOpcodeBase + 690)
    (env : Env p H S V E a c flags script sig key (storeLE 8 w.mem (c.vm + 296) (word d)))
    (frame : Frame p H S V E a c script sig key)
    (shared : Shared H a live old c.vm pair main (storeLE 8 w.mem (c.vm + 296) (word d)))
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN w.mem ∧
      TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (stack : PushStack p (dispatchBase old) c.vm main d 1003) (bound : d + 2 ≤ 1000)
    (room : 136 < a.depth)
    (guard : DisjointRead c.vm 440 (c.thread + 16) 8)
    (items : Span (a.Input p H (storeLE 8 w.mem (c.vm + 296) (word d))) main (24 * 1003))
    (slices : NewEngine.SliceAt w.mem (StackPush.slot main (d + 1)) c.slices.key (word key.length)
        (word c.slices.keyCap) ∧
      NewEngine.SliceAt w.mem (StackPush.slot main d) c.slices.sig (word sig.length)
        (word c.slices.sigCap)) :
    Operands p (a.sp - word 136) main c key.length sig.length d w := by
  have held := frame.place.held
  have deep : 136 ≤ a.depth := by omega
  have lined := frame.place.aligned
  have top := frame.top
  have floor := held.deep
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have ex := frame.code _ opcode
  have low : (a.sp - word 136).toNat = a.sp.toNat - 136 := StackArea.below_nat (by omega)
  have write := held.low held.write deep (n := 1240) (by omega)
  have read := held.low held.read deep (n := 1240) (by omega)
  obtain ⟨pc, r1, r2, r27, -, -, -, -, r14⟩ := call
  have base : a.sp - word 136 + 1192 = dispatchBase old := by
    rw [← shared.place, show (1192 : Word) = word 136 + 1056 from rfl, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  have two {b : Word} {n : Nat} (off : Span a.Off b n) (gap : DisjointRead c.vm 440 b n) :
      Clear [(a.sp - word 136, 1240), (c.vm + 296, 8)] b n := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact held.apart_low off deep (by omega)
    · obtain rfl := List.mem_singleton.mp mem
      exact gap.storeField 296 8 (by decide)
  have kept {b : Word} {n : Nat} (gap : DisjointRead c.vm 440 b n) :
      readLE (storeLE 8 w.mem (c.vm + 296) (word d)) b n = readLE w.mem b n :=
    (gap.storeField 296 8 (by decide)).read_store _ _
  have slot (j : Nat) (hi : j ≤ d + 1) :
      Span (a.Input p H (storeLE 8 w.mem (c.vm + 296) (word d))) (StackPush.slot main j) 24 ∧
        DisjointRead c.vm 440 (StackPush.slot main j) 24 :=
    ⟨items.field (24 * j) 24 (by omega), stack.away.field (24 * j) 24 (by omega)⟩
  exact {
    pc := pc
    regs := ⟨r1.trans link.symm, r2.trans base.symm, r27, r14⟩
    outer := by rw [base, outer]; exact at_.links.1
    code := ⟨⟨by
      have image := (env.code _ opcode).2
      intro i hi
      have gap := Deletion.codeApart stack.update ex.2
      have store : Changes [(c.vm + 296, 8)] w.mem (storeLE 8 w.mem (c.vm + 296) (word d)) :=
        .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _
      have eq := store.byte (.single (gap.storeField 296 8 (by decide))) hi
      exact eq.symm.trans (image i hi), ex⟩, nip.1, nip.2⟩
    frame := ⟨by rw [low]; omega, write, read⟩
    guard := ⟨⟨by have := lined.2.1; omega, env.guard.mono fun _ h => h.read⟩,
      two (env.guard.mono fun _ h => h.away) guard, by
        have := env.bound
        rw [kept guard] at this
        rw [low]
        omega⟩
    engine := ⟨lined.2.2, stack.engine, stack.update.field 296 8 (by decide),
      held.apart_low (env.engine.mono fun _ h => h.away) deep (by omega)⟩
    bound := by omega
    header := three ▸ at_.header
    slices := slices
    slots := fun j _ hi => ⟨(slot j hi).1.mono fun _ h => h.read, by
      have := stack.first
      rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega, two ((slot j hi).1.mono fun _ h => h.away) (slot j hi).2⟩ }

/-- What the step leaves behind. After a verdict, Step continues behind the
opcode. The verdict is the new top item, in place of both operands. -/
def Stepped (p : Permissions) (H : GoHeap) (a : StackArea) (c : Call) (live : Word → Prop)
    (first : Memory) (old main ra data index : Word) (bytes : List UInt8) (pos cap ordinal : Nat)
    (count d : Nat) (flags : Script.Flags) (sig : List UInt8)
    (answer : Except Script.ScriptError Bool) (spent : Nat) (m : Memory) (t : State) : Prop :=
  match answer with
  | .ok bit => PushAfter live first old c.vm main ra c.thread data index bytes (pos + 1) cap
        (d + 1) ordinal (count + 1) t ∧
      ∃ u, t.mem = u.mem ∧ Pushed p H a c main d bit spent m u
  | .error _ => ∃ failure, Spend.derFault flags sig = some failure ∧
      Rejected p H a c failure spent m t

variable {ctx : SpendContext} {capacity : Word} {e fee : Nat}

/-- Every run from the call of the opcode performs one ECDSA signature check of
the Script rule on the main stack. -/
theorem step_served (plain : c.witness = false) (three : c.rows = 1003)
    (call : HandlerCall 172 btcdRV64OpcodeCheckSigBase (btcdRV64DispatchOpcodeBase + 2760)
      (dispatchBase old) c.vm c.thread w)
    (at_ : HandlerFrame p live first old c.vm main ra c.thread data index bytes pos
      capacity.toNat (d + 2) ordinal count step w)
    (link : c.back = btcdRV64DispatchOpcodeBase + 2760)
    (outer : c.outer = btcdRV64ExecuteOpcodeBase + 690)
    (env : Env p H S V E a c flags script sig key (storeLE 8 w.mem (c.vm + 296) (word d)))
    (frame : Frame p H S V E a c script sig key)
    (shared : Shared H a live old c.vm pair main (storeLE 8 w.mem (c.vm + 296) (word d)))
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN w.mem ∧
      TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (stack : PushStack p (dispatchBase old) c.vm main d 1003) (bound : d + 2 ≤ 1000)
    (deep : 136 < a.depth ∧ e ≤ a.depth)
    (guard : DisjointRead c.vm 440 (c.thread + 16) 8)
    (items : Span (a.Input p H (storeLE 8 w.mem (c.vm + 296) (word d))) main (24 * 1003))
    (slices : NewEngine.SliceAt w.mem (StackPush.slot main (d + 1)) c.slices.key (word key.length)
        (word c.slices.keyCap) ∧
      NewEngine.SliceAt w.mem (StackPush.slot main d) c.slices.sig (word sig.length)
        (word c.slices.sigCap))
    (barrier : btcdRV64Barrier.toNat % 4 = 0 ∧ DisjointRead c.vm 440 btcdRV64Barrier 4 ∧
      DisjointRead main (24 * 1003) btcdRV64Barrier 4)
    (type : Span (a.Input p H (storeLE 8 w.mem (c.vm + 296) (word d))) btcdRV64TrueTypeBase
        btcdRV64TrueType.size ∧
      Mapped btcdRV64TrueTypeBase btcdRV64TrueType (storeLE 8 w.mem (c.vm + 296) (word d)))
    (code : Spend.Parses (script.drop c.cur.sep))
    (tx : Spend.TxRead.body (storeLE 8 w.mem (c.vm + 296) (word d)) (c.vm + 8) = ctx.tx.body)
    (input : c.index = ctx.index)
    (valid : c.index < Spend.TxRead.count (storeLE 8 w.mem (c.vm + 296) (word d))
      (c.vm + 8 + 8))
    (left : checkCost H S V E a c (script.drop c.cur.sep) sig
        (storeLE 8 w.mem (c.vm + 296) (word d)) + H.charge 1 ≤
      H.room (storeLE 8 w.mem (c.vm + 296) (word d)))
    (covers : Digest.Covers p H S e fee) (calls : Calls p lib H S V E e fee)
    (setup : Setup p live old first) (image : ParserImage p live first old c.thread)
    (parse : ParseInput p live first old c.thread data capacity bytes)
    (execute : Loaded live old first btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old first btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (nested : DispatchStack p live old c.vm main)
    (clear : DisjointRead (dispatchBase old) 472 c.vm 440)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (owned : Allocated p live old c.vm 440)
    (apart : ∀ b n, Span live b n → DisjointRead main (24 * 1003) b n) :
    Served p lib (Stepped p H a c live first old main ra data index bytes pos capacity.toNat
      ordinal count d flags sig
      (Spend.checkSigAnswer flags ctx .base (script.drop c.cur.sep) sig key)
      (checkCost H S V E a c (script.drop c.cur.sep) sig
        (storeLE 8 w.mem (c.vm + 296) (word d)) + H.charge 1)
      (storeLE 8 w.mem (c.vm + 296) (word d))) w := by
  have ops := operands three call at_ link outer env frame shared nip stack bound deep.1 guard items
    slices
  have inner : 24 * d + 24 ≤ 24 * 1003 := by omega
  have slot : (StackPush.slot main d).toNat % 8 = 0 := by
    have := stack.first
    rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have depth : Room p main c d (storeLE 8 w.mem (c.vm + 296) (word d)) := {
    header := by
      have read (off : Word) (gap : ∀ i : Fin 8, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat) :
          readLE (storeLE 8 w.mem (c.vm + 296) (word d)) (c.vm + off) 8 =
            readLE w.mem (c.vm + off) 8 := DisjointRead.read_field _ _ _ _ _ _ _ gap
      have old := at_.header
      simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd,
        BitVec.ofNat_eq_ofNat] at old ⊢
      exact ⟨(read 288 (by decide)).trans old.1, Scan.read_eight _ _ _,
        (read 304 (by decide)).trans (three ▸ old.2.2)⟩
    space := by omega
    wide := by omega
    engine := ⟨stack.update, barrier.2.1⟩
    slot := ⟨stack.items.field (24 * d) 24 inner, slot,
      barrier.2.2.storeField (24 * d) 24 inner⟩
    barrier := barrier.1 }
  refine (ops.served plain env frame depth (items.field (24 * d) 24 inner) type code tx input
    valid ⟨by omega, deep.2⟩ left covers calls).bind fun t returned => ?_
  generalize Spend.checkSigAnswer flags ctx .base (script.drop c.cur.sep) sig key = answer
    at returned ⊢
  cases answer with
  | error _ => exact .done returned
  | ok bit =>
    have pushed : Pushed p H a c main d bit _ _ t := returned
    have callers := pushed.callers shared (outer.trans at_.links.1.symm) stack clear
      array owned apart
    have header : NewEngine.SliceAt t.mem (c.vm + 288) main (word (d + 1)) 1003 := by
      obtain ⟨heap, ptr, step, eq, -⟩ := pushed.pushed
      have kept := depth.after env.engine step
      rw [eq]
      exact (StackPush.fields (slots := 1003) (three ▸ kept.header)
        ((stack.away.flip).storeField (24 * d) 24 inner) _ _ _).1
    obtain ⟨u, path, same, after⟩ := at_.back (pushed.pc.trans link)
      (pushed.stack.trans shared.place) pushed.thread pushed.nil callers header setup image parse
      execute dispatch nested
    exact .code path (.done ⟨after, t, same, pushed⟩)

end BtcLean.Impl.ISA.RV64.OpCheckSig
