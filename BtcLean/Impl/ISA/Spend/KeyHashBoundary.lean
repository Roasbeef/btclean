import BtcLean.Impl.ISA.Spend.KeyHashFour
import BtcLean.Impl.ISA.Spend.SplitBoundary
import BtcLean.Impl.ISA.Spend.PushExample

/-!
  # Four P2PKH prefixes on the last of three inputs

  The hash contains bytes that would be opcodes outside a push.
  The example payloads are arbitrary bytes. No signature validity
  is needed before the first locking opcode.

  Checked claims:
  * A direct push followed by PUSHDATA1 reaches all four prefixes.
  * Two maximum size PUSHDATA4 pushes occupy 1,050 bytes and
    reach the same four points.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashBoundary

open SplitBoundary (input tx coin coins)
open KeyHashFixture (Prefixes reach_four)

set_option maxRecDepth 65536

private def hash : List UInt8 := List.replicate 20 0xac

private theorem check {sig : List UInt8} {signature key : Script.Token}
    (seq : PushSequence sig [signature, key]) :
    Prefixes 2 3 sig hash signature key := by
  have size : hash.length = 20 := by decide
  have a := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have b := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact reach_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl seq rfl size

/-- Two different push encodings on the last input put the byte
one above zero at the start of the P2PKH program. -/
theorem mixed :
    Prefixes 2 3 PushExample.bytes (List.replicate 20 0xac) ⟨1, [0]⟩ ⟨76, [1]⟩ :=
  check PushExample.seq

private def data (x : UInt8) : List UInt8 := List.replicate 520 x

private def push (x : UInt8) : List UInt8 := [78, 8, 2, 0, 0] ++ data x

/-- The largest pair of legal pushes fills 1,050 bytes and reaches
the same linked positions on the last input of three. -/
theorem maximum :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    sig.length = 1050 ∧
      Prefixes 2 3 sig (List.replicate 20 0xac) ⟨78, a⟩ ⟨78, b⟩ := by
  refine ⟨by decide +kernel, check ?_⟩
  refine PushSequence.cons (op := 78) (suffix := [8, 2, 0, 0] ++ data 76 ++ push 255)
    (token := ⟨78, data 76⟩) (rest := push 255) (by decide +kernel) (by simp [data])
    (by simp [data]) ?_
  exact PushSequence.cons (op := 78) (suffix := [8, 2, 0, 0] ++ data 255)
    (token := ⟨78, data 255⟩) (rest := []) (by decide +kernel) (by simp [data])
    (by simp [data]) .nil

end BtcLean.Impl.ISA.Spend.KeyHashBoundary
