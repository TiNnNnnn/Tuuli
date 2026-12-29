SELECT uuid_key FROM dsl_fd_value
INTERSECT
SELECT uuid_key FROM dsl_fd_value
ORDER BY 1 NULLS LAST;
