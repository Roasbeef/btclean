import BtcLean.Impl.ISA.RV64.ExecutePushResume
import BtcLean.Impl.ISA.RV64.ExecutePayloadView

/-!
  # Preserving RV64 payload slices across later pushes

  Each occupied main-stack slot holds the original data slice.
  A zero-length prefixed push needs no backing-byte read. Nonempty
  slices lie in the source script's protected address range.

  Checked claims:
  * A successful data push establishes its exact slice header and
    contents at the old depth, including any residual capacity.
  * Any earlier item survives another push and the index update.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {out : Memory} {k : Nat}

/-- A pushed item has its exact slice header and payload bytes.
Nonempty payloads are backed by protected original input. -/
def PushItem (p : Permissions) (live : Word → Prop) (m : Memory) (old main data : Word)
    (d pos cap : Nat) (token : Script.Token) (out : Memory) : Prop :=
  let ptr := sliceBase data pos cap token.opcode
  SliceAt out (StackPush.slot main d) ptr (word token.data.length)
    (sliceCapacity pos cap token.opcode) ∧
  (∀ j (hj : j < token.data.length), out (ptr + word j) = token.data[j].toBitVec) ∧
  (0 < token.data.length → PayloadView p live m old ptr token.data)

/-- The linked read and push establish the exact item on an
arbitrary occupied prefix, with a live range whenever nonempty. -/
theorem AfterPush.item
    (done : AfterPush heap (dispatchBase old) vm main g data d 1003 pos capacity.toNat token t)
    (post : PushAfter live m old vm main ra g data index bytes (pos + token.byteSize)
      capacity.toNat (d + 1) ordinal count t)
    (ctx : ParseInput p live m old g data capacity bytes)
    (inside : pos < bytes.length)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (access : 0 < token.data.length →
      Span p.readable (sliceBase data pos capacity.toNat token.opcode) token.data.length) :
    PushItem p live m old main data d pos capacity.toNat token t.mem := by
  obtain ⟨_, _, _, _, _, _, _, header, _, contents⟩ := done
  refine ⟨header, contents, ?_⟩
  intro positive
  have wider : OpcodeTable.width token.opcode ≠ 1 := by
    intro one
    rw [(Script.Token.read_consumes parsed).1] at one
    rw [OpcodeTable.read_of_width_one _ _ one] at parsed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj parsed)
    exact Nat.lt_irrefl 0 positive
  have size := (Script.Token.read_consumes parsed).2.2.2
  rw [List.length_cons, List.length_drop, Script.Token.byteSize] at size
  let start := pos + 1 + Script.Token.lengthFieldSize token.opcode
  have full : start + token.data.length ≤ bytes.length := by unfold start; omega
  have fit := ctx.fits
  have limit := ctx.limit
  have room : start < capacity.toNat := by omega
  rw [sliceBase, ite_eq_right wider, payloadBase_eq room] at contents access ⊢
  have span := ctx.backing.field _ _ full
  have apart := ctx.outside.1.field _ _ full
  exact ⟨access positive, span, apart, by omega,
    fun j hj => (post.kept.byte span apart hj).symm.trans (contents j hj)⟩

/-- Any word read wholly within an earlier slot has the same value. -/
def PriorSlots (main : Word) (d : Nat) (m out : Memory) : Prop :=
  ∀ i, i < d → ∀ off : Word, off.toNat + 8 ≤ 24 →
    readLE out (StackPush.slot main i + off) 8 = readLE m (StackPush.slot main i + off) 8

/-- A prior slot with preserved words and protected backing retains
its exact slice, including the case of an empty payload. -/
theorem PushItem.keep (item : PushItem p live m old main data i pos n token heap)
    (prev : PriorSlots main d heap out) (lt : i < d)
    (kept : Preserved live old 296 m out) :
    PushItem p live m old main data i pos n token out := by
  obtain ⟨header, _, liveData⟩ := item
  refine ⟨?_, fun j hj => (liveData (by omega)).after kept _ hj, liveData⟩
  simp (disch := decide) only [SliceAt, prev i lt]
  exact header

/-- The next index store misses every earlier slot. -/
theorem priorSlots_index
    (sep : DisjointRead vm 440 main (24 * 1003)) (bound : d ≤ 1003)
    (heap : Memory) (next : Word) :
    PriorSlots main d heap (storeLE 8 heap (vm + 160) next) := by
  intro i hi off fits
  have slot := (sep.storeField 160 8 (by decide)).field (24 * i) 24 (by omega)
  apply DisjointRead.read_store
  simpa [StackPush.slot, word] using slot.field off.toNat 8 fits

/-- Step, Next and the two opcode methods preserve every prior
slot word through a successful push, at any depth below capacity. -/
theorem ReadEffects.priorSlots (effects : ReadEffects out heap (base old) vm)
    (done : AfterPush heap (dispatchBase old) vm main g data d 1003 pos n token t)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) :
    PriorSlots main d out t.mem := by
  obtain ⟨_, _, _, _, _, mem, _⟩ := done
  have link : Apart (Next.frame (base old)) main (24 * 1003) := by
    rw [← pushTop, Next.frame, BitVec.add_assoc]
    exact h.separate.storeField 72 8 (by decide)
  have upper : DisjointRead (base old) 296 main (24 * 1003) := by
    rw [← pushTop]
    exact array.storeField 176 296 (by decide)
  intro i hi off fits
  have slot {a : Word} {k : Nat} (gap : DisjointRead a k main (24 * 1003)) :
      DisjointRead a k (StackPush.slot main i + off) 8 := by
    have := h.space
    simpa [StackPush.slot, word] using
      (gap.field (24 * i) 24 (by omega)).field off.toNat 8 fits
  have before := effects.keep (slot upper) (slot link) (slot (h.away.storeField 176 88 (by decide)))
  have prev := StackPush.previous main h.space (by decide)
  have prior : DisjointRead (StackPush.slot main d) 24 (StackPush.slot main i + off) 8 := by
    simpa [StackPush.slot, word] using
      (prev.field (24 * i) 24 (by omega)).field off.toNat 8 fits
  rw [mem]
  exact (afterPayload_read (slot h.separate) (slot (h.away.storeField 296 8 (by decide)))
    prior _ _ _ _).trans before

end BtcLean.Impl.ISA.RV64.Execute
