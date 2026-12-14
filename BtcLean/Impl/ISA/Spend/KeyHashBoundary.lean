import BtcLean.Impl.ISA.Spend.KeyHashHandlers
import BtcLean.Impl.ISA.Spend.KeyHashDigest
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
  * Both examples reach all four linked OP_HASH160 handlers,
    the two btcd Sum replies and both Core constructor calls.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashBoundary

open SplitBoundary (input tx coin coins)
open KeyHashFixture (Prefixes reach_four Handlers handlers_four HashCalls hashCalls_four)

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

private theorem maximumSequence :
    PushSequence (push 76 ++ push 255) [⟨78, data 76⟩, ⟨78, data 255⟩] := by
  refine PushSequence.cons (op := 78) (suffix := [8, 2, 0, 0] ++ data 76 ++ push 255)
    (token := ⟨78, data 76⟩) (rest := push 255) (by decide +kernel) (by simp [data])
    (by simp [data]) ?_
  exact PushSequence.cons (op := 78) (suffix := [8, 2, 0, 0] ++ data 255)
    (token := ⟨78, data 255⟩) (rest := []) (by decide +kernel) (by simp [data])
    (by simp [data]) .nil

/-- The largest pair of legal pushes fills 1,050 bytes and reaches
the same linked positions on the last input of three. -/
theorem maximum :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    sig.length = 1050 ∧
      Prefixes 2 3 sig (List.replicate 20 0xac) ⟨78, a⟩ ⟨78, b⟩ := by
  exact ⟨by decide +kernel, check maximumSequence⟩

private theorem handlers {sig : List UInt8} {signature key : Script.Token}
    (seq : PushSequence sig [signature, key]) :
    Handlers 2 3 sig hash signature key := by
  have size : hash.length = 20 := by decide
  have a := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have b := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact handlers_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl seq rfl size

/-- A direct push and a PUSHDATA1 on input two of three reach
all four hash handlers with the byte one duplicated. -/
theorem mixed_handlers :
    Handlers 2 3 PushExample.bytes (List.replicate 20 0xac) ⟨1, [0]⟩ ⟨76, [1]⟩ :=
  handlers PushExample.seq

/-- Both maximum PUSHDATA4 pushes reach the four hash handlers
with all 520 bytes of the second push duplicated. -/
theorem maximum_handlers :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    Handlers 2 3 sig (List.replicate 20 0xac) ⟨78, a⟩ ⟨78, b⟩ :=
  handlers maximumSequence

private theorem calls {sig : List UInt8} {signature key : Script.Token}
    (seq : PushSequence sig [signature, key]) :
    HashCalls 2 3 sig hash signature key := by
  have size : hash.length = 20 := by decide
  have a := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have b := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact hashCalls_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl seq rfl size

/-- A direct push and a PUSHDATA1 on input two of three reach
the four hash calls with the byte one as the key. -/
theorem mixed_calls :
    HashCalls 2 3 PushExample.bytes (List.replicate 20 0xac) ⟨1, [0]⟩ ⟨76, [1]⟩ :=
  calls PushExample.seq

/-- The two maximum pushes supply the complete 520-byte key to
the four callers, including both modeled Go digest results. -/
theorem maximum_calls :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    let sig := ([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)
    HashCalls 2 3 sig (List.replicate 20 0xac) ⟨78, a⟩ ⟨78, b⟩ :=
  calls maximumSequence

end BtcLean.Impl.ISA.Spend.KeyHashBoundary
