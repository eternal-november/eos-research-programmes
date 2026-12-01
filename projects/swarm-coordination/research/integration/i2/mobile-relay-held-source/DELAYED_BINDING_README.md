# When is it safe to leave a failed-looking cave contact?

[Statement, source law and audit](Delayed_Binding.tex). Restore the [closed return pins](CLOSED_RETURN_README.md) and run `sh reproduce_delayed_binding.sh`.

This changes the earlier primitive: received requests can stay queued even when the source has not settled. Neither an honest negative snapshot nor a future-admission fence retires that request. One complete source transaction or a qualified historical watermark can. A different pairing of the same clock and lag values changes the physically attainable deadline. The companion audit rescored the previously installed return; it is not evidence that this new queued family was independently selected or already installed into that image.
