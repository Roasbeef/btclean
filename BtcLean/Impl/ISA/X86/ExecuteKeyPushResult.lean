import BtcLean.Impl.ISA.X86.ExecutePushResult
import BtcLean.Impl.ISA.Spend.KeyHashPushes

/-!
  # The final key occupies the last stack slot on x86-64

  Checked claims:
  * The final token is the nonempty item in the last stack slot, including when the first
    token was an empty signature.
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

variable {tokens prior more : List Script.Token}

/-- The final token is the nonempty item in the last stack
slot, including when the first token was an empty signature. -/
theorem PushStage.resultForPushesThrough
    (stage : PushStage p live m old fs vm main bp ra g data index bytes cap tokens [] w)
    (seq : Spend.KeyHashPushes bytes tokens)
    (space : PushSpace p (child old) vm main data bytes.length 0 1003)
    (apart : DisjointRead (child old) 440 vm 440) (depth : tokens.length ≤ 1001) :
    PushResult p live m old fs vm main bp ra g data index bytes cap tokens w := by
  obtain ⟨items, prior, token, t, u, rfl, tls, thread, context, path, _, post⟩ := stage
  have width : pushWidth prior + token.byteSize = bytes.length := by
    rw [← pushWidth_append, pushWidth, ← seq.readAll]
    exact seq.parses
  have len : (prior ++ [token]).length = prior.length + 1 := by simp
  have slot : PushSpace p (child old) vm main data bytes.length prior.length 1003 :=
    { space with room := by omega }
  have fields := post.done.context path slot apart context
  obtain ⟨pc, stack, base, g', fs', lo, hi, nil, val, _, header, _⟩ := post.done.back
  refine ⟨⟨pc, stack, base, g'.trans thread, fs'.trans tls, lo, hi, nil, val⟩,
    post.saved, post.kept, fields, ?_, post.err, ?_, ?_, post.done.charged, ?_, items,
    token, by simp, seq.lastBounds (key := token) (by simp), by simp [Spend.pushTruth], ?_⟩
  · rw [← width]
    exact post.done.next
  · rw [len, Nat.add_sub_cancel, post.done.index, word, BitVec.truncate,
      BitVec.setWidth_ofNat_of_le (by decide)]
  · rw [len, Nat.add_sub_cancel]
    exact post.done.position
  · rw [len]
    exact header
  rw [len, Nat.add_sub_cancel, show bytes.length - token.byteSize = pushWidth prior by omega]
  exact post.item

end BtcLean.Impl.ISA.X86.Execute
