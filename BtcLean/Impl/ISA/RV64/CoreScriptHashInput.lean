import BtcLean.Impl.ISA.HeapTrail
import BtcLean.Impl.ISA.RV64.CoreScriptHashObject

/-!
  # A script that a call may read but not change

  The function reads its scripts long after it has changed other memory.
  This module says what it needs: the script is in use and lies outside the
  ranges that may change.

  Checked claims:
  * The script is still there after any steps within the bound.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open CoreSpend
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A script that is in use and apart from the ranges `rs`. The bound on the
length is that of EvalScript, unless the caller names another one. -/
structure ScriptInput (p : Permissions) (H : Heap (Data p)) (m : Memory)
    (rs : List (Word × Nat)) (obj data : Word) (code : List UInt8) (limit : Nat := 10000) :
    Prop where
  /-- The script. -/
  script : ScriptAt p m obj data code limit
  /-- The object is in use. -/
  objectOwned : H.Owned m obj 32
  /-- So are the bytes. -/
  owned : H.Owned m data code.length
  /-- The object is not in the ranges. -/
  objectClear : ∀ r ∈ rs, Apart r (obj, 32)
  /-- Neither are the bytes. -/
  clear : ∀ r ∈ rs, Apart r (data, code.length)

variable {p : Permissions} {H : Heap (Data p)} {m heap : Memory}
  {rs qs news : List (Word × Nat)} {obj data : Word} {code : List UInt8}
  {limit : Nat}

/-- A range in use stays apart from every block that is new since then. -/
private theorem later {r : Word × Nat} (own : H.Owned m r.1 r.2) (clear : ∀ q ∈ rs, Apart q r)
    (trail : HeapTrail H rs m heap news) (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) :
    ∀ q ∈ qs, Apart q r := by
  intro q mem x hit other
  obtain ⟨b, mem', part⟩ := inside q mem
  rcases List.mem_append.mp mem' with mem' | mem'
  · exact clear b mem' x (part x hit) other
  · obtain ⟨b', own', hit'⟩ := trail.fresh b mem' x (part x hit) (own.hit other)
    exact clear b' own' x hit' other

/-- The same after further steps, for a callee's bound inside the present one. -/
theorem ScriptInput.later (h : ScriptInput p H m rs obj data code limit)
    (trail : HeapTrail H rs m heap news) (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r)
    (bound : limit < 2 ^ 64 := by decide) : ScriptInput p H heap qs obj data code limit := by
  have gap : Clear rs obj 32 := Clear.apart (r := (obj, 32)) h.objectClear
  have gap' : Clear rs data code.length := Clear.apart (r := (data, code.length)) h.clear
  have size := trail.keeps.read (h.objectOwned.field 28 4 (by decide)) (gap.field 28 4 (by decide))
  have first := trail.keeps.read (h.objectOwned.head 8 (by decide))
    (by simpa using gap.field 0 8 (by decide))
  have value : (word code.length).toNat = code.length := by
    have := h.script.small
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, h.script.even, h.script.objectRead, h.script.read, ?_, h.script.small⟩, ?_, ?_, ?_,
    ?_⟩
  · have old := h.script.object
    unfold Core.Storage at old ⊢
    rw [show obj + 28 = obj + BitVec.ofNat 64 28 from rfl, size, first]
    exact old
  · exact (trail.keeps.argument (value.symm ▸ h.owned) (value.symm ▸ gap')).trans h.script.bytes
  · exact fun i lt => (trail.keeps _ (h.objectOwned i lt) fun r mem => gap r mem i lt).2
  · exact fun i lt => (trail.keeps _ (h.owned i lt) fun r mem => gap' r mem i lt).2
  · exact CoreScriptHash.later (r := (obj, 32)) h.objectOwned h.objectClear trail inside
  · exact CoreScriptHash.later (r := (data, code.length)) h.owned h.clear trail inside

/-- The script is still there. -/
theorem ScriptInput.now (h : ScriptInput p H m rs obj data code limit)
    (trail : HeapTrail H rs m heap news) (bound : limit < 2 ^ 64 := by decide) :
    ScriptAt p heap obj data code limit :=
  (h.later (qs := []) trail (by simp) bound).script

end BtcLean.Impl.ISA.RV64.CoreScriptHash
