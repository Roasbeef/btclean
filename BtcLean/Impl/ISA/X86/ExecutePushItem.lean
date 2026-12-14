import BtcLean.Impl.ISA.X86.ExecutePushAdvance

/-!
  # Stack slots backed by a live x86-64 script

  The Go stack stores a slice header. Its data is still in the
  selected script and the capacity reflects the original slice.
  An empty prefixed push can have a different pointer even though
  it does not expose a byte.

  Checked claims:
  * A checked push leaves the exact header and payload in its slot.
  * Retaining the script and stack prefix retains every earlier
    header and its data.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

/-- A stack slot contains the original slice and every pushed byte.
A nonempty slice is readable and lies within the script. -/
structure PushItem (p : Permissions) (m : Memory) (main data : Word)
    (size pos cap d : Nat) (token : Script.Token) : Prop where
  /-- The pointer, length and capacity are those selected by Next. -/
  header : SliceAt m (StackPush.slot main d) (sliceBase data pos cap token.opcode)
    (word token.data.length) (sliceCapacity pos cap token.opcode)
  /-- A nonempty slice addresses live bytes within the script. -/
  source : 0 < token.data.length → ∃ start,
    sliceBase data pos cap token.opcode = data + word start ∧ start + token.data.length ≤ size
  /-- Every byte of a nonempty payload can be read. -/
  readable : 0 < token.data.length →
    UserSpan p.readable (sliceBase data pos cap token.opcode) token.data.length
  /-- The addressed bytes equal the token data. -/
  contents : ∀ i (hi : i < token.data.length),
    m (sliceBase data pos cap token.opcode + word i) = token.data[i].toBitVec

/-- The appended item refers to the payload of the token read by Step. -/
theorem PushedSlice.item
    (done : PushedSlice p s sp vm main data bytes pos cap d slots token ordinal count u t)
    (path : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (fits : bytes.length ≤ cap) :
    PushItem p t.mem main data bytes.length pos cap d token := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, header⟩ := done.back
  obtain ⟨_, _, _, _, _, _, _, _, published, _⟩ := path
  exact ⟨header, fun pos => ⟨_, published.bounds fits pos⟩, done.readable, done.contents⟩

/-- A preserved script and unchanged prefix of headers retain the
full representation of an earlier item in the new memory. -/
theorem PushItem.keep {heap : Memory}
    (item : PushItem p out main data bytes.length pos capacity.toNat d token)
    (ctx : ParseInput p live m old g data capacity bytes)
    (before : Preserved live old 296 m out) (after : Preserved live old 296 m heap)
    (same : ∀ off n : Nat, off + n ≤ 24 * (d + 1) →
      readLE heap (main + word off) n = readLE out (main + word off) n) :
    PushItem p heap main data bytes.length pos capacity.toNat d token := by
  refine ⟨?_, item.source, item.readable, ?_⟩
  · have field (k : Nat) (small : k ≤ 16) :
        readLE heap (StackPush.slot main d + word k) 8 =
        readLE out (StackPush.slot main d + word k) 8 := by
      have h := same (24 * d + k) 8 (by omega)
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at h
      exact h
    obtain ⟨a, b, c⟩ := item.header
    exact ⟨(field 0 (by decide)).trans a, (field 8 (by decide)).trans b,
      (field 16 (by decide)).trans c⟩
  intro i hi
  obtain ⟨_, ptr, fits⟩ := item.source (Nat.zero_lt_of_lt hi)
  have span := ctx.backing.field _ token.data.length fits
  have gap := ctx.outside.1.field _ token.data.length fits
  have value := item.contents i hi
  rw [ptr] at value ⊢
  exact (after.byte span gap hi).trans ((before.byte span gap hi).symm.trans value)

end BtcLean.Impl.ISA.X86.Execute
