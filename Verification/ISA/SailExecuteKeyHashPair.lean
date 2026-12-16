import SailExecuteKeyHashRequest

/-!
  # Sail pairing of the opcode and nested pop

  Pair the instructions of the handler, nipN and the jump through
  the existing allocation trampoline. The endpoint is still the
  runtime request. No allocation reply has been supplied.

  Checked claims:
  * The reached request retains the constructor fields and the same
    checked pop and return in the original client policy.
  * Sail steps reach the pinned allocation entry with the request.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old live permissions)
open PushFixture (ram ordinary)
open Execute (HashRequest hashBase)
open EngineWitness.KeyHash (AtRequest FromConstructor)
open Tokenizer (sliceCapacity sliceBase)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- The same engine and script headers survive the opcode fetch,
charge and dispatch. -/
theorem Paired.constructorKept (run : Paired m i sig h signature key w) :
    FromConstructor m i sig h w.mem := by
  obtain ⟨s, u, t, built, ⟨⟨_, _, _, _, _, _, _, _, _, lock⟩, _, post⟩, _⟩ := run
  have held : FromConstructor m i sig h t.mem :=
    ⟨s, liftReturn within (execute_returned built.1), lock⟩
  obtain ⟨z, ⟨a, b, c, path, call, pre, pc, step, ret, tail, read, result⟩, _, mem⟩ :=
    post.path
  exact held.charge ⟨a, b, c, path.mono allowed, call, pre.mono allowed, pc,
    liftStep allowed step, ret, tail.mono allowed, read, result⟩ mem

/-- Enlarging the access sets keeps the original handler and the
same checked nipN entry, return and saved slice. -/
theorem originalRequest {sp vm g value len cap : Word} {d : Nat}
    (req : HashRequest hashPolicy sp vm g value len cap d s w) :
    HashRequest permissions sp vm g value len cap d s w := by
  have sub : hashPolicy.Within permissions :=
    ⟨(images_within ram HashImages).1, within.2⟩
  obtain ⟨v, b, t, head, entry, start, stack, k, pop, ret, last, site, ptr, n, room,
    left, right, jump⟩ := req.path
  exact ⟨⟨v, b, t, head.mono sub, entry, start, stack, k, pop.mono sub, ret,
    liftStep sub last, site, ptr, n, room, left, right, jump.mono sub⟩,
    req.pc, req.link, req.stack, req.thread, req.descriptor, req.mem⟩

/-- The paired Steps lead to the same runtime request as the checked
pop. The four executable intervals survive up to that entry. -/
structure Requested (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (s w : State) : Prop where
  /-- The caller has charged the operation on the duplicated key. -/
  dispatch : Paired m i sig h signature key s
  /-- The checked handler reaches runtime.newobject under certified fetches. -/
  narrow : HashRequest hashPolicy (hashBase old) (EngineWitness.window 0) 0x6000
    (sliceBase 0xc000 signature.byteSize sig.length key.opcode)
    (word key.data.length) (sliceCapacity signature.byteSize sig.length key.opcode) 2 s w
  /-- Each instruction up to this request is paired with Sail. -/
  sail : Relation.ReflTransGen (PairedIn ram HashImages) s w
  /-- The allocator and caller images still match their pins. -/
  text : Loaded ram HashImages w.mem

/-- The paired allocation request also has the original checked
handler path over the very same key slice and states. -/
theorem Requested.client (run : Requested m i sig h signature key s w) :
    AtRequest sig signature key s w :=
  originalRequest run.narrow

/-- The paired handler enters the allocator on the real selected
input with matching Sail steps all the way to its next call. -/
theorem Paired.allocate (run : Paired m i sig h signature key s)
    (handler : NewEngine.Loaded live old s.mem btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess ram btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size))
    (guard : readLE m (0x6000 + 16) 8 = 0x7000) :
    ∃ w, Requested m i sig h signature key s w := by
  have text := run.hashLoaded handler
  obtain ⟨w, req⟩ := run.request text guard
  have checked := req.trace
  exact ⟨w, run, req, paired_segment ordinary hashGap text checked (by rw [req.pc]; decide),
    text.after checked⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Paired.constructorKept
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.originalRequest
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Requested.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Paired.allocate

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
