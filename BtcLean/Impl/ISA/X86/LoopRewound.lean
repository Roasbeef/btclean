import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.LoopPrimed
import BtcLean.Impl.ISA.LoopSeparator
import BtcLean.Impl.ISA.X86.LoopBoard

/-!
  # The tokenizer before an empty script on x86-64

  Step skips an empty script, so it does not put this script in the tokenizer. The proof about the
  end of the loop asks for a memory in which the script starts. This module gives one.

  Checked claims:
  * Some memory with other bytes only in the tokenizer and before it has the tokenizer before the
    first opcode.
  * Each of the two memories comes from the other by steps that take nothing from the heap.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE storeLE)
open BtcLean.Impl.ISA.Loop (TokenAt)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {m heap : Memory}
  {vm : Word} {rs : List (Word × Nat)}

/-- Writes to objects of the routine cost nothing, and they can be taken back. -/
theorem spent_changes (own : ∀ r ∈ rs, GoOwned p H a I r.1 r.2 m) (writes : Changes rs m heap) :
    GoSpent H a.sp rs 0 m heap ∧ GoSpent H a.sp rs 0 heap m := by
  have same : ∀ x, H.records x → heap x = m x := fun x mine => writes x fun r mem => by
    by_contra! inside
    have bad := ((own r mem).safe.2 _ inside).user
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact bad mine
  exact ⟨.plain same fun x _ away => writes x away,
    .plain (fun x mine => (same x mine).symm) fun x _ away => (writes x away).symm⟩

/-- A memory with the tokenizer before the first opcode of a script. -/
theorem rewound (m : Memory) (text : Word) (size cap : Nat) :
    ∃ heap, Changes [(vm + word 168, 8), (vm + word 176, 88)] m heap ∧
      readLE heap (vm + 168) 8 = 0 ∧ TokenAt vm text size cap 0 heap ∧
      readLE heap (vm + 208) 4 = 0xffffffff := by
  have far {b k n c : Nat} (m : Memory) (x : Word) (gap : b + k ≤ c ∨ c + n ≤ b)
      (fits : b + k ≤ 440 ∧ c + n ≤ 440) :
      readLE (storeLE k m (vm + word b) x) (vm + word c) n = readLE m (vm + word c) n :=
    (Segwit.gap_disjoint gap (by omega) (by omega)).read_store _ _
  -- The words of eight bytes, and then the two of four bytes.
  let l : Segwit.Fields := [(168, 8, 0), (176, 8, text), (184, 8, word size), (192, 8, word cap),
    (248, 8, 0)]
  have old (off : Nat) (v : Word) (fits : off + 8 ≤ 204 ∨ 212 ≤ off ∧ off + 8 ≤ 440)
      (found : Segwit.look off l none = some v) :
      readLE (storeLE 4 (storeLE 4 (Segwit.puts m vm l) (vm + word 204) 0) (vm + word 208)
        0xffffffff) (vm + word off) 8 = v :=
    ((far (b := 208) (k := 4) _ _ (by omega) (by omega)).trans
      (far (b := 204) (k := 4) _ _ (by omega) (by omega))).trans (Segwit.puts_new found)
  refine ⟨storeLE 4 (storeLE 4 (Segwit.puts m vm l) (vm + word 204) 0) (vm + word 208) 0xffffffff,
    ?_, old 168 0 (by decide) rfl, ⟨old 176 text (by decide) rfl, old 184 _ (by decide) rfl,
      old 192 _ (by decide) rfl, ?_, old 248 0 (by decide) rfl⟩, ?_⟩
  · have cell : (vm + word 176, 88) ∈ [(vm + word 168, 8), (vm + word 176, 88)] :=
      .tail _ (.head _)
    have at_ (k : Nat) : vm + word (176 + k) = vm + word 176 + BitVec.ofNat 64 k := by
      rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ((Segwit.puts_changes (parts := [(168, 8), (176, 88)]) rfl).trans
      (.store cell (by decide) (at_ 28) _ _)).trans (.store cell (by decide) (at_ 32) _ _)
  · exact (far (b := 208) (k := 4) (c := 204) (n := 4) _ _ (by omega) (by omega)).trans
      (Loop.read_four _ _ _)
  · exact Loop.read_four _ _ _

end BtcLean.Impl.ISA.X86.Loop
