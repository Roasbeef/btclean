import BtcLean.Impl.ISA.RV64.EngineParsing
import BtcLean.Impl.ISA.RV64.ParseComplete

/-!
  # Passing a complete Go script slice to the RV64 parser

  Each constructor iteration reloads the capacity from the actual
  slice header. A push uses that value when computing its payload.
  The parser image and original script bytes survive the allocations
  and both loop spills.

  Checked claims:
  * The linked parser call on any complete, bounded script returns
    nil, preserving the constructor frame outside the child slots.
  * Both the cursor and index advance on a checked path.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 16384

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {g sp data : Word}
  {bytes : List UInt8}

/-- A represented script in a valid Go slice which parses to the end.
The code, guard and live tables are shared by both iterations. -/
structure ParseInput (p : Permissions) (live : Word → Prop) (m : Memory) (sp g data cap : Word)
    (bytes : List UInt8) : Prop where
  /-- Both linked functions have the needed permissions and separation. -/
  access : Parse.Readable p (child sp) g data bytes
  /-- The script and opcode metadata are outside the constructor. -/
  outside : OutsideTables sp 296 data bytes.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The script bytes are live through allocation. -/
  backing : Span live data bytes.length
  /-- The original memory holds the represented script. -/
  contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec
  /-- The script fits within its capacity. -/
  fits : bytes.length ≤ cap.toNat
  /-- The Go capacity is a nonnegative signed integer. -/
  limit : cap.toNat < 2 ^ 63
  /-- The independent token reader accounts for every script byte. -/
  valid : Spend.Parses bytes

variable {cap : Word}

/-- The reached parser call on the represented slice returns nil
with the constructor's index and cursor safely stored. -/
theorem ParseInput.run {cursor : Word} {i : Nat} {s : State}
    (ctx : ParseInput p live m sp g data cap bytes) (image : ParserImage p live m sp g)
    (env : Setup p live sp m)
    (kept : Preserved live sp 296 m heap) (limit : bytes.length ≤ 10000)
    (req : ParseRequest heap sp g cursor data (word bytes.length) cap i s) :
    Returns p s (fun t => t.pc = btcdRV64NewEngineBase + 930 ∧ t.regs 2 = sp ∧
      t.regs 27 = g ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ AfterParse sp cursor i heap t.mem) := by
  obtain ⟨pc, rs, out⟩ := s
  obtain ⟨dest, link, stack, thread, version, ptr, len, capacity, mem⟩ := req
  dsimp only at dest link stack thread version ptr len capacity mem
  subst pc out
  have prev := kept.trans (Core.Heap.of_framed (saveIteration_framed heap sp cursor i))
  have size : bytes.length < 2 ^ 31 := by omega
  have top : rs 2 = child sp + 224 := stack.trans (child_top sp).symm
  have guard : (readLE (saveIteration heap sp cursor i) (rs 27 + 16) 8).toNat <
      (child sp).toNat := by
    rw [thread, prev _ _ image.guard image.apart]
    exact image.room
  have access : Parse.Readable p (child sp) (rs 27) (rs 11) bytes := by
    rw [thread, ptr]
    exact ctx.access
  have contents : ∀ j (hj : j < bytes.length),
      saveIteration heap sp cursor i (rs 11 + word j) = bytes[j].toBitVec := by
    intro j hj
    rw [ptr]
    exact (prev.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  obtain ⟨before, after, path, ret, last, ⟨back, rsp, tg, zero, nil⟩, saved⟩ :=
    Parse.returns_complete access (image.parser.after prev).1 (image.next.after prev).1 top
      version len (by rw [link]; decide +kernel) guard (env.after prev).disabled contents
      (image.afterTables ctx.outside prev) size
      (by rw [capacity]; exact ctx.fits) (by rw [capacity]; exact ctx.limit) ctx.valid
  exact ⟨before, after, path, ret, last, back.trans link, rsp.trans (child_top sp),
    tg.trans thread, zero, nil, saved⟩

/-- The size check, parser call and reloads advance one constructor
iteration on any complete script in a represented Go slice. -/
theorem ParseInput.step {args : Nat → Word}
    (ctx : ParseInput p live m sp (args 27) data cap bytes)
    (image : ParserImage p live m sp (args 27)) (env : Setup p live sp m) :
    ParseStep p live m sp args data cap bytes :=
  stepOfReturn env (fun kept limit req => ctx.run image env kept limit req)

end BtcLean.Impl.ISA.RV64.NewEngine
