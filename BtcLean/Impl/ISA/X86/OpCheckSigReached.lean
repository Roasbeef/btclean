import BtcLean.Impl.ISA.TokenSliceRoom
import BtcLean.Impl.ISA.X86.ExecuteCheckOpened
import BtcLean.Impl.ISA.X86.ExecuteKeyScript
import BtcLean.Impl.ISA.X86.OpCheckSigReady
import BtcLean.Impl.ISA.X86.OpCheckSigVerdict
import BtcLean.Impl.ISA.X86.ServedSegment

/-!
  # btcd's x86-64 engine calls the CHECKSIG opcode of a key script

  The unlocking script has pushed the signature last. The locking script has
  pushed the key.

  Checked claims:
  * The opcode finds its operands, the transaction and all linked data.
  * It returns to the dispatcher with the answer of the Script rule for one
    signature check.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.Spend.TxRead (Spans SameHeader body)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word sliceBase sliceCapacity)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine (child Success)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

/-- The operands of the opcode for a key script: the key at the start of the
locking script and the signature in the unlocking script. -/
def operands (r : Nat → Word) (vm script cap : Word) (pos : Nat) (sig key : Script.Token) :
    Args where
  key := sliceBase (r 0) 0 (r 1).toNat key.opcode
  keyCap := sliceCapacity 0 (r 1).toNat key.opcode
  sig := sliceBase script pos cap.toNat sig.opcode
  sigCap := sliceCapacity pos cap.toNat sig.opcode
  vm := vm

variable {p : Permissions} {lib : Library} {H : GoHeap} {live : Word → Prop}
  {old fs vm pair main ra script len sigCap alt : Word} {m : Memory} {r : Nat → Word}
  {bytes pk : List UInt8} {pos d depth e fee shaFee checkFee askFee : Nat}
  {sig key : Script.Token} {s w v : State} {flags : Script.Flags} {ctx : SpendContext}

/-- The stack pointer of the opcode in the names of the dispatcher. -/
theorem entry_top : dupBase (child old) + 128 = child old - 72 := by
  rw [dupBase, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

/-- At this call, the locking script is still the active one. -/
private theorem call_active
    (call : KeyCall p live m old fs vm pair main ra script sigCap r bytes pk pos d sig key s.mem w
      v) : PushContext v.mem vm 1 := by
  obtain ⟨⟨u, w', -, -, counted, -, entry⟩, -⟩ := call
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := counted.context
  exact ⟨(entry.engine 152 8 (by decide)).trans h1, (entry.engine 136 8 (by decide)).trans h2, h3,
    (entry.engine 328 8 (by decide)).trans h4, (entry.engine 424 8 (by decide)).trans h5,
    (entry.engine 360 8 (by decide)).trans h6, (entry.engine 312 1 (by decide)).trans h7⟩

/-- At this call, the engine holds the transaction that NewEngine got. -/
theorem call_body
    (call : KeyCall p live m old fs vm pair main ra script sigCap r bytes pk pos d sig key s.mem w
      v)
    (success : Success p live old fs vm pair m r script len sigCap main alt s)
    (spans : Spans (Fixed p live old) m (r 7)) : body v.mem (vm + 8) = body m (r 7) := by
  have active := call_active call
  obtain ⟨⟨u, w', -, -, counted, -, entry⟩, -, -, locked⟩ := call
  have byte (x : Word) (fixed : Fixed p live old x) : v.mem x = m x := fixed.2.byte entry.kept
  have moved : SameHeader v.mem (r 7) (vm + 8) := fun k => by
    refine ((locked.opened success active).tx k).trans (Spans.keep byte ?_).symm
    exact spans.header.field (8 * k.val) 8 (by have := k.isLt; omega)
  exact moved.body.trans (spans.body byte)

/-- When the engine calls OP_CHECKSIG of a key script, every run returns to the
dispatcher with the answer of the Script rule. -/
theorem engine_served
    (call : KeyCall p live m old fs vm pair main ra script sigCap r bytes pk pos d sig key s.mem w
      v)
    (success : Success p live old fs vm pair m r script len sigCap main alt s)
    (clear : NewEngine.Clear old vm 440) (outside : DisjointRead main (24 * 1003) (child old) 440)
    (place : Place p H live old (r 14) depth m) (image : Image p (Lasting live old) m)
    (calls : Calls p lib H e fee shaFee checkFee askFee (Lasting live old) m)
    (steady : Steady lib) (deep : 2200 + e ≤ depth)
    (ask : Question p live old r m (operands r vm script sigCap pos sig key) flags pk sig.data
      key.data ctx.index) (tx : body m (r 7) = ctx.tx.body)
    (ready : Ready p H fee shaFee checkFee askFee depth live old pair main r
      (operands r vm script sigCap pos sig key) pk sig.data v.mem) (small : d + 2 ≤ 1000) :
    Served p lib (fun t =>
      CheckSigReturned p live old fs vm main (r 14) d flags sig.data
        (checkSigAnswer flags ctx .base pk sig.data key.data) v.mem t ∧
      Returned p H vm main d flags sig.data (checkSigAnswer flags ctx .base pk sig.data key.data)
        v t ∧
      GoEffect p writerAssert H (child old - 72) (late old vm main d)
        (opcodeCost H fee shaFee checkFee askFee (operands r vm script sigCap pos sig key)
          (cursor pair r) pk sig.data v.mem) v.mem t.mem) v := by
  have active := call_active call
  obtain ⟨⟨u, w', -, -, counted, -, entry⟩, keyItem, sigItem, locked⟩ := call
  have user := image.user
  have around := ready.around
  have objects := Separate.of success clear outside
  have data := returnedFrame success
  have items := success.2.2.2.2.2.2.2.2.2.2.2.1
  have readVm : Span p.readable vm 440 := data.engine.1.2.1.mono fun _ h => h.2
  have readPair : Span p.readable pair 48 := data.array.1.2.1.mono fun _ h => h.2
  have readMain : Span p.readable main (24 * 1003) := items.1.2.1.mono fun _ h => h.2
  have top : v.regs 4 = child old - 72 := entry.top.trans entry_top
  have thread : v.regs 14 = r 14 := entry.thread.1
  have header : RV64.NewEngine.SliceAt v.mem (vm + 288) main (word (d + 2)) (word 1003) := by
    have h := counted.header
    simp only [RV64.NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
    exact ⟨(entry.engine 288 8 (by decide)).trans h.1,
      (entry.engine 296 8 (by decide)).trans h.2.1, (entry.engine 304 8 (by decide)).trans h.2.2⟩
  have inside : InEngine p H depth live old vm pair main r m v.mem :=
    ⟨around, fun x last => last.byte entry.kept, objects, locked.opened success active,
      ready.cached⟩
  have frame := around.frame place inside.same
  have source (off n : Nat) (fits : off + n ≤ 440) :
      Source p H (area old depth) v.mem (vm + word off) n :=
    spared_source (around.engine.field off n fits) (readVm.field off n fits)
  have enter : GoEnter p H depth 48 btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig
      (Lasting live old) m v := by
    refine ⟨⟨entry.pc, rfl, rfl, entry.zero.1, entry.zero.2⟩,
      (image.code (btcdAMD64OpcodeCheckSigBase, btcdAMD64OpcodeCheckSig) (by simp [texts])).now
        frame, ?_, ?_⟩
    · rw [entry.link]
      decide
    · rw [top, thread]
      exact frame
  have slots : Items p H (area old depth) (Lasting live old) v.mem vm main d 1003 := by
    have written : Span p.writable vm 440 := data.engine.2.1.mono fun _ h => h.2
    have writeMain : Span p.writable main (24 * 1003) := items.2.1.mono fun _ h => h.2
    simp only [RV64.NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at header
    have count := around.engine.field 296 8 (by decide)
    have slot := around.items.field (24 * d) 24 (by omega)
    exact {
      table := ⟨source 288 8 (by decide), header.1⟩
      count := {
        read := readVm.field 296 8 (by decide)
        write := written.field 296 8 (by decide)
        safe := count.mono fun _ h => h.safe
        off := count.mono fun _ h => h.away
        apart := fun x last => by
          simpa using (objects.engine x 1 (single last.1)).storeField 296 8 (by decide) 0
            (by decide) }
      limit := ⟨source 304 8 (by decide), header.2.2⟩
      room := by omega
      small := by decide
      slot := {
        read := readMain.field (24 * d) 24 (by omega)
        write := writeMain.field (24 * d) 24 (by omega)
        safe := slot.mono fun _ h => h.safe
        off := slot.mono fun _ h => h.away
        apart := fun x last => by
          simpa using (objects.items x 1 (single last.1)).storeField (24 * d) 24 (by omega) 0
            (by decide) }
      apart := (((objects.table.flip.storeField 296 8 (by decide))).field (24 * d) 24
        (by omega)) }
  have run := opcode_run (q := operands r vm script sigCap pos sig key) (cur := cursor pair r)
    (flags := flags) (script := pk) (sig := sig.data) (key := key.data) (ctx := ctx) enter calls
    image deep entry.receiver (by rw [top]; exact slots) (by omega)
    (by
      simp only [RV64.NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at header
      exact header.2.1)
    (by
      rw [top]
      exact spared_source (around.items.field (24 * (d + 1)) 24 (by omega))
        (readMain.field (24 * (d + 1)) 24 (by omega)))
    keyItem.header sigItem.header
    (fun heap effect => by
      rw [top] at effect ⊢
      have ⟨given, same⟩ := (inside.after place.held effect).given ask ⟨readVm, readPair⟩
        data.array.2.2.1
      exact ⟨given, same.trans tx⟩)
    rfl ready.room
  refine (run.fsBase steady).mono fun t ⟨⟨back, done, effect⟩, segment⟩ => ?_
  rw [top] at effect
  have result := returned_done user around place.held objects (by omega) top
    (entry.link.trans rfl) header (segment.trans entry.thread.2) back done effect
  rw [thread] at result
  exact ⟨result, done, effect⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
