import BtcLean.Impl.ISA.RV64.CoreLegacyFlow
import BtcLean.Impl.ISA.RV64.CoreLegacyRow

/-!
  # The state after the inputs of a legacy hash on RV64

  The script and the registers of the input loop are no longer needed.

  Checked claims:
  * A block that ends in a call of a writing service appends the bytes
    that it passes and keeps the live registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Serialize
open CoreSha (Service library saved)
open Core.Sha (Buffered)
open Core.Bip143 (scriptLength scriptData outputBytes)
open Eval.WitnessHash

set_option maxRecDepth 65536

/-- The state after the inputs, with the message so far. -/
structure Tail (sp tx gp tp : Word) (i : Nat) (base : Memory) (bytes : List UInt8) (off : Word)
    (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = here + off
  /-- The live registers. -/
  live : Rest sp tx gp tp i t.regs
  /-- The changes since the loops started. -/
  mem : Changes (spots sp hot) base t.mem
  /-- The message so far. -/
  data : Buffered t.mem (sp + mainAt) bytes

variable {p : Permissions} {sp script tx gp tp off back src len obj ptr amount o w : Word}
  {base tmp : Memory} {i j n : Nat} {bytes input : List UInt8} {g : Nat → Word}
  {t u : State} {post : State → Prop} {ts : List (Word × Nat)}

/-- The live registers of the input loop include these. -/
theorem Flow.tail (h : Flow sp script tx gp tp i base j bytes off t) :
    Tail sp tx gp tp i base bytes off t :=
  ⟨h.pc, ⟨h.live.top, h.live.gp, h.live.tp, h.live.hash, h.live.tx, h.live.signed⟩, h.mem, h.data⟩

/-- A block without a store keeps the message. -/
theorem Tail.on (h : Tail sp tx gp tp i base bytes off t) (pc : u.pc = here + back)
    (same : u.mem = t.mem) (live : Rest sp tx gp tp i u.regs) :
    Tail sp tx gp tp i base bytes back u :=
  ⟨pc, live, same ▸ h.mem, same ▸ h.data⟩

/-- A service keeps the live registers. -/
theorem Rest.served {rs : List (Word × Nat)} (h : Rest sp tx gp tp i g)
    (pt : Point sp tmp rs g off t) : Rest sp tx gp tp i t.regs :=
  h.same fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pt.top.trans h.top.symm
    all_goals exact pt.kept _ (by decide)

/-- The state after a service that appended its input. -/
theorem Tail.served (h : Changes (spots sp hot) base tmp) (live : Rest sp tx gp tp i g)
    (pt : Point sp tmp (spots sp quiet) g off t) (data : Buffered t.mem (sp + mainAt) bytes) :
    Tail sp tx gp tp i base bytes off t :=
  ⟨pt.pc, live.served pt, h.trans (StackBlock.spots_cover pt.mem (by decide)), data⟩

/-- A count follows. -/
theorem Tail.count (h : Tail sp tx gp tp i base bytes off t) (env : Env p sp base)
    (call : Call .count sp u.regs t.mem (sp + mainAt) back u)
    (live : Rest sp tx gp tp i u.regs) (r11 : u.regs 11 = src)
    (fits : bytes.length + 9 < 2 ^ 64) (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, (∀ q ∈ saved, v.regs q = u.regs q) → Tail sp tx gp tp i base
      (bytes ++ CompactSize.encode (UInt64.ofBitVec src)) back v → Served p (library p) post v) :
    Served p (library p) post u := by
  have nine := CompactSize.encode_length_le (UInt64.ofBitVec src)
  exact serveCount call (env.within h.mem (by decide)) even r11 h.data rfl (by omega)
    fun v pt grown => next v pt.kept (.served h.mem live pt grown)

/-- A 32-bit field is stored in a local and written. -/
theorem Tail.copy (h : Tail sp tx gp tp i base bytes off t) (env : Env p sp base)
    (run : CheckedArrives p t (fun u =>
      Call .write sp u.regs (storeLE 4 t.mem (sp + o) w) (sp + mainAt) back u ∧
      Rest sp tx gp tp i u.regs ∧ u.regs 11 = sp + o ∧ u.regs 12 = 4#64))
    {x : UInt32} (val : w.truncate 32 = x.toBitVec) (fits : bytes.length + 4 < 2 ^ 64)
    (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Tail sp tx gp tp i base (bytes ++ Codec.encode x) back v →
      Served p (library p) post v)
    (room : (o - 128#64).toNat + 4 ≤ 48 := by decide)
    (span : (o - below.1).toNat + 4 ≤ 4928 := by decide)
    (gap : ∀ q ∈ [(o, 4)], ∀ i : Fin 104,
      q.2 ≤ (mainAt + BitVec.ofNat 64 i.val - q.1).toNat := by decide)
    (far : ∀ q ∈ quiet, ∀ i : Fin 4, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat := by decide) :
    Served p (library p) post t := by
  obtain ⟨u, path, call, live, r11, r12⟩ := run
  have temps : Changes (spots sp [(o, 4)]) t.mem (storeLE 4 t.mem (sp + o) w) :=
    spotStore (r := (o, 4)) (by simp) (by simp) _ _
  have total : Changes (spots sp hot) base (storeLE 4 t.mem (sp + o) w) :=
    h.mem.trans (spotStore (r := (128#64, 48)) (by simp [hot]) room _ _)
  exact .code path (serveWrite call (env.within total (by decide)) even r11 r12
    (h.data.changes temps (clearSpot sp mainAt 104 gap))
    (SerializerWord.read32 (v := x) (by
      rw [Btcd.RiscV.readLE_store32]
      simpa using val)) (env.load o 4 span)
    (clearSpot sp o 4 far) fits fun v pt grown => next v (.served total live pt grown))

end BtcLean.Impl.ISA.RV64.CoreLegacy
