import BtcLean.Impl.ISA.RV64.ExecuteCheckOpened
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigStep
import BtcLean.Impl.ISA.RV64.OpCheckSigAround
import BtcLean.Impl.ISA.RV64.OpCheckSigArrived
import BtcLean.Impl.ISA.RV64.OpCheckSigDepths
import BtcLean.Impl.ISA.RV64.OpCheckSigOpened
import BtcLean.Impl.ISA.RV64.OpCheckSigReady
import BtcLean.Impl.ISA.Spend.PushOpcodes
import BtcLean.Impl.ISA.TokenSliceRoom

/-!
  # btcd's RV64 engine calls the CHECKSIG opcode of a key script

  The unlocking script has pushed the signature last. The locking script has
  pushed the key.

  Checked claims:
  * The opcode finds its operands, the transaction and all linked data.
  * It answers with the Script rule for one signature check.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized)

set_option maxRecDepth 32768

/-- The addresses of the opcode call for a key script. The arguments are the
registers of NewEngine, the objects of the constructor and the place of the
signature in the unlocking script. -/
def engineCall (r : Nat → Word) (vm pair script cap : Word) (pos : Nat) (sig key : Script.Token) :
    Call where
  thread := r 27
  back := btcdRV64DispatchOpcodeBase + 2760
  outer := btcdRV64ExecuteOpcodeBase + 690
  vm := vm
  slices := {
    key := sliceBase (r 10) 0 (r 12).toNat key.opcode
    keyCap := (sliceCapacity 0 (r 12).toNat key.opcode).toNat
    sig := sliceBase script pos cap.toNat sig.opcode
    sigCap := (sliceCapacity pos cap.toNat sig.opcode).toNat }
  cur := ⟨pair, 2, 1, r 10, (r 12).toNat, 0⟩
  index := (r 14).toNat

variable {p : Permissions} {H : GoHeap} {S V E : Service} {a : StackArea} {live : Word → Prop}
  {old vm pair main b data : Word} {m heap out : Memory} {i pos cap : Nat} {token : Script.Token}

/-- A pushed item is readable for the opcode. -/
theorem Shared.payload (h : Shared H a live old vm pair main heap)
    (item : PushItem p live m old main data i pos cap token out)
    (kept : Preserved live old 296 m heap) :
    SigParse.Bytes p H a heap (sliceBase data pos cap token.opcode) token.data := by
  by_cases zero : token.data.length = 0
  · refine ⟨?_, fun j hj => by omega⟩
    rw [zero]
    exact ⟨by have := (sliceBase data pos cap token.opcode).isLt; omega,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  refine ⟨?_, (item.2.2 (by omega)).after kept⟩
  obtain ⟨access, backing, outside, -, -⟩ := item.2.2 (by omega)
  have spared := h.live _ _ backing outside
  exact ⟨spared.1, fun i hi => (spared.2 i hi).input (access.2 i hi)⟩

/-- The pops of the opcode change only the depth of the main stack, so the
engine still holds the arguments of NewEngine. -/
theorem popped_fields {r : Nat → Word} {script alt len sigCap : Word} {s w : State} {d : Nat}
    (locked : Locked vm pair s.mem w.mem)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (active : PushFields w.mem vm 1) :
    CheckFields vm pair r m (storeLE 8 w.mem (vm + 296) (word d)) := by
  have field (off k : Nat) (fits : off + k ≤ 296 ∨ 304 ≤ off ∧ off + k ≤ 440) :
      readLE (storeLE 8 w.mem (vm + 296) (word d)) (vm + word off) k =
        readLE w.mem (vm + word off) k := by
    refine DisjointRead.read_store (DisjointRead.atOffsets vm fun j => ?_) _ _
    have := j.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change 8 ≤ (2 ^ 64 - 296 + _) % _
    omega
  have now : PushFields (storeLE 8 w.mem (vm + 296) (word d)) vm 1 := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := active
    exact ⟨(field 152 8 (by decide)).trans h1, (field 136 8 (by decide)).trans h2,
      (field 424 8 (by decide)).trans h3, (field 360 8 (by decide)).trans h4,
      (field 312 1 (by decide)).trans h5, (field 328 8 (by decide)).trans h6⟩
  exact (locked.after fun a n read => read.away.2.2.1.read_store _ _).opened success now

/-- The engine lies outside all frames from the dispatcher to the wrapper. -/
theorem frames_apart (frame : DispatchStack p live old vm main)
    (clear : NewEngine.Clear old vm 440) : DisjointRead (dispatchBase old) 472 vm 440 := by
  intro i hi
  have one := pushApart frame.engine clear i hi
  have two := (separate clear).1 i hi
  rw [← pushTop, ← BitVec.sub_sub, BitVec.toNat_sub] at two
  have := (vm + BitVec.ofNat 64 i - dispatchBase old).isLt
  change 296 ≤ (2 ^ 64 - 176 + _) % _ at two
  omega

variable {lib : Library} {r : Nat → Word} {script alt ra len sigCap : Word} {s step w : State}
  {pk : List UInt8} {sig key : Script.Token} {flags : Script.Flags} {ctx : SpendContext}
  {d e fee : Nat}

/-- When the engine calls OP_CHECKSIG of a key script, every run performs the
Script rule's signature check on the pushed key and the item below it. -/
theorem engine_served
    (arrived : AtCheckSig p live m old vm main ra (r 27) (r 10) 1 pk key.byteSize (r 12).toNat
      (d + 2) 1 0 step w)
    (keyItem : PushItem p live m old main (r 10) (d + 1) 0 (r 12).toNat key w.mem)
    (sigItem : PushItem p live m old main script d pos sigCap.toNat sig w.mem)
    (locked : Locked vm pair s.mem w.mem)
    (keySlice : key.data.length ≤ (sliceCapacity 0 (r 12).toNat key.opcode).toNat ∧
      (sliceCapacity 0 (r 12).toNat key.opcode).toNat < 2 ^ 63)
    (sigSlice : sig.data.length ≤ (sliceCapacity pos sigCap.toNat sig.opcode).toNat ∧
      (sliceCapacity pos sigCap.toNat sig.opcode).toNat < 2 ^ 63)
    (sizes : pk.length ≤ 526 ∧ sig.data.length ≤ 520 ∧ key.data.length ≤ 520)
    (parsed : Spend.Parses pk) (bound : d + 2 ≤ 1000)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (setup : Setup p live old m) (image : ParserImage p live m old (r 27))
    (parse : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (execute : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (clear : NewEngine.Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (images : Images p H live old S V E a (r 27) m) (depths : Depths p H S V E a)
    (size : r 11 = word pk.length)
    (set : (r 15).truncate 32 = Spend.btcdFlagWord flags)
    (cache : SigCache.Allowed p V.allows (Far p live old) m (r 16))
    (spans : Spans (Far p live old) m (r 13)) (aligned : Aligned m (r 13))
    (sized : Sized m (r 13)) (tx : Spend.TxRead.body m (r 13) = ctx.tx.body)
    (index : (r 14).toNat = ctx.index) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (ready : Ready H S V E a (engineCall r vm pair script sigCap pos sig key) live old main pk
      sig.data d w.mem)
    (small : e ≤ a.depth) (covers : Digest.Covers p H S e fee)
    (calls : Calls p lib H S V E e fee) :
    Served p lib (Stepped p H a (engineCall r vm pair script sigCap pos sig key) live m old main
      ra (r 10) 1 pk key.byteSize (r 12).toNat 1 0 d flags sig.data
      (Spend.checkSigAnswer flags ctx .base pk sig.data key.data)
      (checkCost H S V E a (engineCall r vm pair script sigCap pos sig key) pk sig.data
        (storeLE 8 w.mem (vm + 296) (word d)) + H.charge 1)
      (storeLE 8 w.mem (vm + 296) (word d))) w := by
  obtain ⟨-, call, at_⟩ := arrived
  have data := returnedFrame success
  have engine := data.engine
  have stack := (pushStackOfReturn (.of success) setup parse free clear frame array).atDepth
    (i := d)
    (by omega)
  obtain ⟨around, more⟩ := ready.around.stored 296 (word d) (by decide)
  have store {b : Word} {n : Nat} (gap : DisjointRead vm 440 b n) :
      readLE (storeLE 8 w.mem (vm + 296) (word d)) b n = readLE w.mem b n :=
    (gap.storeField 296 8 (by decide)).read_store _ _
  have kept : Preserved live old 296 m (storeLE 8 w.mem (vm + 296) (word d)) :=
    fun b n span away => (store (engine.apart span)).trans (at_.kept b n span away)
  have opened := popped_fields (d := d) locked success at_.fields
  have tables := image.afterTables parse.outside kept
  have text : SigParse.Bytes p H a (storeLE 8 w.mem (vm + 296) (word d)) (r 10) pk := by
    have spared := around.live _ _ parse.backing parse.outside.1
    exact ⟨⟨spared.1, fun i hi => (spared.2 i hi).input ((parse.access.lookup i hi).2.2.1.2 i hi)⟩,
      fun j hj => (kept.byte parse.backing parse.outside.1 hj).trans (parse.contents j hj)⟩
  have lined : a.sp.toNat % 8 = 0 := by
    have := frame.aligned
    rw [← around.place, BitVec.toNat_add] at this
    change (a.sp.toNat + 1056) % _ % 8 = 0 at this
    omega
  obtain ⟨env, same⟩ := images.env (c := engineCall r vm pair script sigCap pos sig key)
    (flags := flags) (script := pk) rfl around kept opened tables
    ⟨engine.1.2.1, data.array.1.2.1⟩ engine.2.2.1 set cache (by simp [engineCall, word]) rfl size
    spans aligned sized text (around.payload keyItem kept) (around.payload sigItem kept)
  have good : Frame p H S V E a (engineCall r vm pair script sigCap pos sig key) pk sig.data
      key.data := {
    place := ⟨⟨lined, images.guard.2, engine.2.2.1⟩, depths.held, fun t mem =>
      (images.code t (.tail _ (List.mem_append_right _ mem))).2.1⟩
    code := fun t mem => (images.code t (.tail _ (List.mem_append_left _ mem))).2.1
    even := by
      change (btcdRV64DispatchOpcodeBase + 2760) &&& ~~~1 = btcdRV64DispatchOpcodeBase + 2760
      decide +kernel
    deep := depths.deep
    hash := depths.hash
    top := depths.top
    fits := by
      refine ⟨⟨Nat.one_lt_two, by change 2 < 2 ^ 63; decide⟩, ?_, ⟨parse.fits, parse.limit⟩,
        Nat.zero_le _⟩
      change (pair + word 1 * 24).toNat % 8 = 0
      have := data.array.2.2.1
      rw [BitVec.toNat_add]
      change (pair.toNat + 24) % _ % 8 = 0
      omega
    small := by omega
    limit := ⟨sizes.2.1, sizes.2.2⟩
    caps := ⟨sigSlice, keySlice⟩ }
  have nip := images.code _ (.head _)
  have barrier := images.barrier
  have type := images.data (btcdRV64TrueTypeBase, btcdRV64TrueType) (.tail _ (.head _))
  have outer := frames_apart frame clear
  have wide (x : Word) : word x.toNat = x := by simp [word]
  have items := success.2.2.2.2.2.2.2.1
  have roomy : 424 ≤ a.depth := by have := depths.deep.1; omega
  have drop : pk.drop (engineCall r vm pair script sigCap pos sig key).cur.sep = pk := rfl
  have served := step_served (pair := pair) (capacity := r 12) (ctx := ctx)
      rfl rfl call at_ rfl rfl env good
    around ⟨(nip.after at_.kept).1, nip.2.1⟩ stack bound ⟨by omega, small⟩
    (engine.apart (far_span images.guard.1).1)
    ⟨around.items.1, fun i hi => (around.items.2 i hi).input (items.1.2.1.2 i hi)⟩
    ⟨by rw [show word (engineCall r vm pair script sigCap pos sig key).slices.keyCap = _ from
        wide _]; exact keyItem.1, by
      rw [show word (engineCall r vm pair script sigCap pos sig key).slices.sigCap = _ from
        wide _]; exact sigItem.1⟩
    ⟨setup.flag.1, engine.apart setup.protectedFlag,
      items.apart (setup.protectedFlag.mono fun _ h => .inl (.inl h))⟩
    ⟨around.inputs type.1, fun i hi => ((type.1.2 i hi).byte kept).trans (type.2 i hi)⟩
    (by rw [drop]; exact parsed) (same.trans tx) index
    (by
      rw [← Spend.TxRead.body_inputs]
      exact (congrArg (fun b => (r 14).toNat < b.inputs.val.length) (same.trans tx)).mpr
        (index ▸ valid))
    (by rw [drop]; exact ready.room.trans_eq more.symm)
      covers calls setup image parse execute dispatch frame outer array engine
    fun b n span => items.apart (span.mono fun _ h => .inl (.inl h))
  exact served

end BtcLean.Impl.ISA.RV64.OpCheckSig
