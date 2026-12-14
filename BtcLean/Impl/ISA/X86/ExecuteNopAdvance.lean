import BtcLean.Impl.ISA.X86.ExecuteNopStep

/-!
  # Continuing the counted x86-64 Step loop

  After the stack check, Step advances the opcode index and compares
  the signed tokenizer cursor with the script length. At a live
  cursor the execution loop calls Step and Next again.

  Checked claims:
  * If the next byte is another OP_NOP, the checked trace reaches
    its tokenizer return with the updated operation count, original
    slice and preserved caller state. Reads outside the stack
    and engine see the same bytes.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}
  {n k : Nat}

variable {buf len capacity : Word}

/-- With another byte to consume, Step returns false and nil.
The execution loop enters the tokenizer again at the next cursor. -/
theorem NopCheckedFor.next
    (req : NopCheckedFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk k t)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (more : k + 1 < pk.length) (limit : pk.length ≤ 10000) :
    CheckedArrives p t
      (ToNext (repeatCall t.mem (child old) vm (word k)) (child old) fs vm (r 14)) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, ptr, data, idx, _, nil, view⟩ := req
  dsimp only at addr top thread seg lo hi ptr data idx nil view ⊢
  subst pc tls
  have keep := data.2.2.2.2
  have method := images.method.after keep
  have loop := images.loop.after keep
  have frame := region ctx.access.layout.write env.write
  have cursor := view.cursor
  have size := view.size
  rw [BitVec.add_assoc] at cursor size
  rw [← thread]
  exact repeatNext method.1 method.2.1 (engine.apart method.2.2.1)
    (separate (free _ _ images.method.2.2.1 images.method.2.2.2))
    loop.1 loop.2.1 (engine.apart loop.2.2.1) engine.1.2.1 engine.2.1
    (region ctx.access.layout.read env.read) frame (separate clear) data.1 top ptr lo hi
    idx nil cursor size more limit data.2.1.1 data.2.1.2.1 (.inr rfl)
    (by rw [thread]; exact ctx.access.guard)
    (by rw [thread]; exact separate (free _ _ ctx.guard ctx.apart))
    (by rw [thread]; exact engine.apart ctx.guard)
    (by rw [thread, keep _ _ ctx.guard ctx.apart]; exact enough frame ctx.room (by decide))

/-- With another byte to consume, Step returns false and nil.
The execution loop enters the tokenizer again at the next cursor. -/
theorem NopChecked.next (req : NopChecked live m old fs vm main (r 5) ra (r 14) (r 0) pk k t)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (more : k + 1 < pk.length) (limit : pk.length ≤ 10000) :
    CheckedArrives p t
      (ToNext (repeatCall t.mem (child old) vm (word k)) (child old) fs vm (r 14)) := by
  exact NopCheckedFor.next req engine env images ctx free clear more limit

/-- The next OP_NOP returns from the linked tokenizer with the
updated opcode index and all data for the next counted step. -/
theorem NopCheckedFor.advance
    (req : NopCheckedFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk k t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440)
    (more : k + 1 < pk.length) (limit : pk.length ≤ 10000) (op : pk[k + 1] = 97)
    (next : CheckedArrives p t
      (ToNext (repeatCall t.mem (child old) vm (word k)) (child old) fs vm (r 14))) :
    CheckedArrives p t (fun u =>
      NopTokenFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk k u ∧
        NopPreserved old vm t.mem u.mem) := by
  have engine := (returnedFrame h).engine
  obtain ⟨initial, u, run, call⟩ := next
  obtain ⟨_, _, _, _, _, _, _, _, data, _, context, nil, view⟩ := req
  have apart := separate clear
  have ⟨_, _, _, _, _, _, _, _, before⟩ := call
  have after : StepData live m old vm main (r 5) ra buf len capacity 1 u.mem := by
    rw [before]
    exact data.repeated free clear item (itemEngine h) (fun _ _ span => engine.apart span) _
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (idx : ∀ j : Fin n, 8 ≤ (off + BitVec.ofNat 64 j.val - 160).toNat) :
      readLE u.mem (vm + off) n = readLE t.mem (vm + off) n := by
    rw [before]
    exact repeatField apart fits idx _ _
  have current : ScriptView u.mem (vm + 176) (r 0) pk (k + 1) := by
    refine ⟨(same _ _ (by decide) (by decide)).trans view.basePtr, ?_, ?_,
      ctx.afterBytes after.2.2.2.2⟩
    · rw [BitVec.add_assoc, same _ _ (by decide) (by decide), ← BitVec.add_assoc]
      exact view.size
    rw [BitVec.add_assoc, same _ _ (by decide) (by decide), ← BitVec.add_assoc]
    exact view.cursor
  obtain ⟨_, v, path, _, last, token⟩ :=
    call.readToken h env ctx free clear after.2.2.2.2 current
      ((same _ _ (by decide) (by decide)).trans nil) more limit
  rw [op] at token
  have ⟨_, _, _, _, _, _, _, _, out, _⟩ := token
  refine ⟨initial, v, run.trans (path.tail last), ⟨⟨_, token⟩, ?_⟩, ?_⟩
  case refine_2 =>
    rw [out, before]
    intro a n stack obj
    exact (tokenStores_read (stack.storeField 112 8 (by decide))
      (obj.storeField 176 88 (by decide)) _ _ _).trans (repeatRead stack obj _ _)
  have kept (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (tok : ∀ j : Fin n, 88 ≤ (off + BitVec.ofNat 64 j.val - 176).toNat) :
      readLE v.mem (vm + off) n = readLE u.mem (vm + off) n := by
    rw [out]
    exact tokenStores_read
      (by simpa using (apart.storeField 112 8 (by decide)).field off.toNat n fits)
      (DisjointRead.atOffsets _ tok) _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [out]
    exact after.token free clear item (itemEngine h) (fun _ _ span => engine.apart span) _ _
  · rw [kept _ _ (by decide) (by decide), before, (repeatSlots apart data.1 _).1]
    exact (BitVec.ofNat_add ..).symm
  simp (disch := decide) only [NopContextAt, kept, same]
  exact context

/-- The next OP_NOP returns from the linked tokenizer with the
updated opcode index and all data for the next counted step. -/
theorem NopChecked.advance (req : NopChecked live m old fs vm main (r 5) ra (r 14) (r 0) pk k t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440)
    (more : k + 1 < pk.length) (limit : pk.length ≤ 10000) (op : pk[k + 1] = 97) :
    CheckedArrives p t (NopToken live m old fs vm main (r 5) ra (r 14) (r 0) pk k) := by
  have next := req.next (returnedFrame h).engine env images ctx free clear more limit
  obtain ⟨initial, v, run, token, _⟩ :=
    NopCheckedFor.advance req h env ctx free clear item more limit op next
  exact ⟨initial, v, run, token⟩

end BtcLean.Impl.ISA.X86.Execute
