import BtcLean.Impl.ISA.RV64.ExecuteReadInitial

/-!
  # The first token from the linked RV64 Execute entry

  The constructor returned a fresh engine after checking both
  scripts. The selected script can start with a direct or prefixed
  data push. This path stops at the executeOpcode entry, before
  the opcode method can charge an operation or update the stack.

  Checked claims:
  * The public wrapper and loop reach Step, retire the nested Next
    return and pass the exact first token to executeOpcode.
  * The unread suffix parses, the byte cursor equals the first
    token size and the ordinal, opcode index and count are zero.
  * All caller links, receiver pointers and original live reads
    outside the constructor frame survive.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm g data : Word} {r : Nat → Word} {m out : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {heap : Memory}
  {old pair script len capacity main alt ra : Word}
  {respond : State → Option State}

variable {sigCap : Word}

/-- The first Step invocation starts from the returned engine.
It reaches the actual opcode entry with the caller slots and the
original live memory outside the constructor frame preserved. -/
def FirstRead (p : Permissions) (live : Word → Prop) (m : Memory) (old vm ra g data : Word)
    (bytes : List UInt8) (cap : Nat) (token : Script.Token) (rest : List UInt8)
    (s t : State) : Prop :=
  ∃ step, CheckedTrace p (invoke s ra) step ∧ AtStep s.mem (base old) vm ra g step ∧
    ReadPath p (base old) vm g data bytes 0 cap 0 0 token rest step t ∧
    SavedCalls t.mem (base old) vm ra ∧ readLE t.mem (vm + 256) 8 = 0 ∧
    Preserved live old 296 m t.mem

/-- A successful constructor and a represented nonempty initial
script suffice to run the public Execute entry up to the first
executeOpcode call. This includes every successful push width.
The scriptSig runs first unless it is empty. -/
theorem readFirst (ret : Returned p live respond old vm pair main alt r m script len sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (ptr : (if len = 0 then r 10 else script) = data)
    (size : (if len = 0 then r 11 else len) = word bytes.length)
    (space : (if len = 0 then r 12 else sigCap) = capacity)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000) (ra : Word) :
    ∃ token rest, Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest) ∧
      Spend.Parses rest ∧ CheckedArrives p (invoke s ra)
        (FirstRead p live m old vm ra (r 27) data bytes capacity.toNat token rest s) := by
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have dataAt := returnedFrame success
  have layout := ReadLayout.ofParser env images image ctx dataAt.engine clear free
  have enoughStack : (readLE s.mem (r 27 + 16) 8).toNat < (child old).toNat := by
    rw [dataAt.kept _ _ image.guard image.apart]
    exact image.room
  have room := enough ctx.access.layout.write env.write enoughStack
  obtain ⟨⟨pc, rs, heap⟩, prefixRun, entry⟩ :=
    toStep success (reuse free images.wrapper) (reuse free images.loop)
      images.wrapper.2.2.2 images.loop.2.2.2 layout.write layout.aligned layout.apart
      (stack.trans (caller old).symm) (caller_nonzero env stack) layout.guard layout.guardAway
      room.1 ra
  have original := entry
  obtain ⟨dest, link, top, recv, g, mem⟩ := entry
  dsimp only at dest link top recv g mem
  subst pc heap
  have frame := saved_framed s.mem (base old) vm ra
  have method := frame.mapped layout.methodAway (images.method.after dataAt.kept).1
  have next := frame.mapped layout.nextAway (image.next.after dataAt.kept).1
  have guard := frame _ _ layout.guardAway
  obtain ⟨input, prev, nil⟩ := firstInput success env image ctx layout ptr size space ra
  obtain ⟨scripts, index, _⟩ := success.headers
  have two : readLE s.mem (vm + 136) 8 = 2 := by
    simpa [BitVec.add_assoc] using scripts.2.1
  have idx := (frame _ _ (layout.apart.field 152 8 (by decide))).trans index
  have size := (frame _ _ (layout.apart.field 136 8 (by decide))).trans two
  obtain ⟨opcode, count⟩ := initialCounters success
  have op := (frame _ _ (layout.apart.field 160 8 (by decide))).trans opcode
  have charged := (frame _ _ (layout.apart.field 376 8 (by decide))).trans count
  have access : ReadLayout p (base old) vm (rs 27) data bytes := by rw [g]; exact layout
  have low : (readLE (saved s.mem (base old) vm ra) (rs 27 + 16) 8).toNat <
      (base old).toNat := by rw [g, guard]; exact room.2.2
  have valid : (if len = 0 then (1 : Word) else 0) = 0 ∨
      (if len = 0 then (1 : Word) else 0) = 1 := by split <;> simp
  have result := readStep (ordinal := 0) (count := 0) access method next link top recv low
    idx (size.trans (scriptCount_first valid).symm) (ScriptIndex.first valid) input prev op charged
    nonempty (by omega) ctx.fits ctx.limit
    (by simpa using ctx.valid)
  rw [g] at result
  obtain ⟨token, rest, parsed, tail, t, trace, path⟩ := result
  have full := path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, post⟩ := path
  obtain ⟨_, _, _, _, _, _, err, _, _, _, effects⟩ := post
  exact ⟨token, rest, parsed, tail, t, prefixRun.trans trace, _, prefixRun, original, full,
    effects.savedCalls layout.apart, err.trans nil,
    effects.preserved free dataAt.kept dataAt.engine⟩

end BtcLean.Impl.ISA.RV64.Execute
