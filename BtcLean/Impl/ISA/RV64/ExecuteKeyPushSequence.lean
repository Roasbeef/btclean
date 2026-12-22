import BtcLean.Impl.ISA.RV64.ExecutePushSequence
import BtcLean.Impl.ISA.Spend.KeyHashPushes

/-!
  # The final item retains its original offset on RV64

  Checked claims:
  * The last item in the unlocking script is a nonempty bounded payload at its exact
    offset in the original script.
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

variable {prior tokens : List Script.Token}

/-- The last item in a pair of pushes is a nonempty bounded
payload at its exact offset in the original script. -/
theorem PushItems.lastForPushes (items : PushItems p live m old main data n tokens heap)
    (seq : Spend.KeyHashPushes bytes tokens) (nonempty : 0 < bytes.length) :
    ∃ token, tokens.getLast? = some token ∧ 0 < token.data.length ∧ token.data.length ≤ 520 ∧
      Spend.pushTruth tokens = Script.castToBool token.data ∧
      PushItem p live m old main data (tokens.length - 1) (bytes.length - token.byteSize)
        n token heap := by
  have ne := mt seq.nil_iff.mpr (List.ne_nil_of_length_pos nonempty)
  obtain ⟨prior, eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  generalize tokens.getLast ne = token at eq
  subst tokens
  obtain ⟨pos, bound⟩ := seq.lastBounds (key := token) (by simp)
  have sum := seq.parses
  rw [Spend.Parses, seq.readAll, List.map_append, List.sum_append] at sum
  refine ⟨token, by simp, pos, bound, by simp [Spend.pushTruth], ?_⟩
  simpa [← sum] using items.top

end BtcLean.Impl.ISA.RV64.Execute
